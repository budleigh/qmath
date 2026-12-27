#!/usr/bin/env python3
"""
Palomar Registry (https://palomar-registry.org) preflight, submission, review,
explicit-consent registration, and catalog-recording helper for qmath.

Implements the official Palomar agent protocol:
  https://submit.palomar-registry.org/llms.txt

Usage:
  ./scripts/publish_palomar.py preflight <paper-slug>
  ./scripts/publish_palomar.py submit <paper-slug> [--commit <40-sha>] [--authorization-relationship maintainer]
  ./scripts/publish_palomar.py status <paper-slug>
  ./scripts/publish_palomar.py review <paper-slug>
  ./scripts/publish_palomar.py register <paper-slug> --review-sha256 <sha256> --confirm-human-consent [--record-id]
  ./scripts/publish_palomar.py withdraw <paper-slug>
  ./scripts/publish_palomar.py record-id <paper-slug> <PALOMAR-ID> [--version 1]

Security & Policy Notes:
  - Registration (POST /register) permanently publishes the repository snapshot,
    commit, and editorial review. Per Palomar policy, this script NEVER calls
    POST /register automatically; it requires both --review-sha256 (copied from
    `review`) and --confirm-human-consent.
  - Private bearer tokens are stored in .palomar_tokens/<slug>.json (chmod 0600,
    gitignored) and are never printed to logs.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
SUBMIT_BASE = "https://submit.palomar-registry.org"
DATA_BASE = "https://data.palomar-registry.org"
TOKEN_DIR = ROOT_DIR / ".palomar_tokens"
DEFAULT_REPO = "budleigh/qmath"

ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
ALLOWED_CHALLENGE_IMPORT_PREFIXES = ("Mathlib", "Init", "Lean", "Std", "Batteries", "TauCeti", "CSLib")
COMPILED_ARTIFACT_SUFFIXES = {".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"}
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
PALOMAR_ID_RE = re.compile(r"^PALOMAR-[0-9]{4}-[0-9]{2}-[0-9]{2}-[0-9]{6}$")


def http_json(method, url, payload=None, bearer_token=None):
    """Send an HTTP JSON request and return (status, parsed_json_or_text)."""
    headers = {
        "Accept": "application/json",
        "User-Agent": "qmath-palomar-client/1.0 (+https://github.com/budleigh/qmath)",
    }
    data = None
    if bearer_token:
        headers["Authorization"] = f"Bearer {bearer_token}"
    if payload is not None:
        data = json.dumps(payload).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            try:
                return resp.status, json.loads(raw) if raw else {}
            except json.JSONDecodeError:
                return resp.status, {"raw": raw}
    except urllib.error.HTTPError as exc:
        raw = exc.read().decode("utf-8", errors="replace")
        try:
            err_obj = json.loads(raw) if raw else {}
        except json.JSONDecodeError:
            err_obj = {"raw": raw[:500]}
        return exc.code, err_obj


def strip_lean_comments(text):
    """Remove Lean line (`-- ...`) and block (`/- ... -/`) comments for static scans."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i:i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i:i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def has_lean_module_header(path):
    """Check whether a regular .lean file begins with Lean 4's `module` header
    (allowing leading ordinary comments / blank lines)."""
    lines = path.read_text(encoding="utf-8").splitlines()
    in_block_comment = False
    for line in lines:
        s = line.strip()
        if in_block_comment:
            if "-/" in s:
                in_block_comment = False
            continue
        if not s or s.startswith("--"):
            continue
        if s.startswith("/-") and not s.startswith("/-!"):
            if "-/" not in s[2:]:
                in_block_comment = True
            continue
        return s == "module"
    return False


def detect_repo_slug():
    """Infer owner/repo from git remote origin, falling back to DEFAULT_REPO."""
    try:
        out = subprocess.check_output(
            ["git", "-C", str(ROOT_DIR), "remote", "get-url", "origin"],
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
        m = re.search(r"github\.com[:/]([A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+?)(?:\.git)?$", out)
        if m:
            return m.group(1)
    except Exception:
        pass
    return DEFAULT_REPO


def current_head_sha():
    return subprocess.check_output(
        ["git", "-C", str(ROOT_DIR), "rev-parse", "HEAD"], text=True
    ).strip()


def lookup_registration_identity(repo, project_path, comparator_path):
    """Query Palomar's read-only registration-identities endpoint for an existing ID."""
    key = f"{repo.lower()}\x00{project_path}\x00{comparator_path}".encode("utf-8")
    digest = hashlib.sha256(key).hexdigest()
    status, data = http_json("GET", f"{DATA_BASE}/registration-identities/{digest}.json")
    if status == 200 and isinstance(data, dict):
        return data
    return None


def cmd_preflight(args):
    """Run local mechanical preflight checks mirroring PalomarSubmission requirements."""
    slug = args.slug
    paper_dir = ROOT_DIR / "papers" / slug
    lean_dir = paper_dir / "lean"
    failures = []
    warnings = []

    def fail(msg):
        print(f"[FAIL] {msg}", file=sys.stderr)
        failures.append(msg)

    def ok(msg):
        print(f"[PASS] {msg}")

    def warn(msg):
        print(f"[WARN] {msg}")
        warnings.append(msg)

    print(f"=== Palomar Local Mechanical Preflight: {slug} ===")

    # 1. Exactly one conventional LICENSE file at repo root
    license_candidates = [
        p for p in ROOT_DIR.iterdir()
        if p.is_file() and re.fullmatch(r"(?i)(LICENSE|LICENCE|COPYING|UNLICENSE|OFL)(\.(md|markdown|txt))?", p.name)
    ]
    if len(license_candidates) == 1:
        ok(f"Root license file exists: {license_candidates[0].name} ({license_candidates[0].stat().st_size:,} bytes)")
    else:
        fail(f"Expected exactly 1 root LICENSE file, found {len(license_candidates)}")

    # 2. Every committed .lean file across the repo (plus all files in this paper's lean/)
    # must use `module` and have <= 10,000 lines (Palomar scans the full checked-out commit).
    lean_candidates = set()
    try:
        tracked_lean = subprocess.check_output(
            ["git", "-C", str(ROOT_DIR), "ls-files", "*.lean"], text=True
        ).splitlines()
        for rel in tracked_lean:
            p = ROOT_DIR / rel
            if p.exists() and ".lake" not in p.parts:
                lean_candidates.add(p)
    except Exception:
        pass
    if lean_dir.is_dir():
        for p in lean_dir.rglob("*.lean"):
            if ".lake" not in p.parts:
                lean_candidates.add(p)

    repo_lean_files = sorted(lean_candidates)
    for p in repo_lean_files:
        if p.is_symlink():
            fail(f"Symlink .lean file not allowed by Palomar: {p.relative_to(ROOT_DIR)}")
            continue
        line_count = len(p.read_text(encoding="utf-8").splitlines())
        if line_count > 10_000:
            fail(f"{p.relative_to(ROOT_DIR)} has {line_count} lines (Palomar cap is 10,000)")
        if p.name != "lakefile.lean" and not has_lean_module_header(p):
            fail(f"{p.relative_to(ROOT_DIR)} is missing leading Lean 4 `module` header")
    ok(f"Scanned {len(repo_lean_files)} committed/project .lean file(s) for `module` header and 10,000-line cap")

    # 3. Required project files in papers/<slug>/lean
    for fname in ("lean-toolchain", "lake-manifest.json", "comparator.json", "formalization.yaml"):
        if (lean_dir / fname).is_file():
            ok(f"Found lean/{fname}")
        else:
            fail(f"Missing lean/{fname}")

    has_toml = (lean_dir / "lakefile.toml").is_file()
    has_lean = (lean_dir / "lakefile.lean").is_file()
    if has_toml ^ has_lean:
        ok(f"Found single Lakefile: {'lakefile.toml' if has_toml else 'lakefile.lean'}")
    else:
        fail("lean/ must contain exactly one of lakefile.toml or lakefile.lean")

    # 4. Validate comparator.json and Challenge/Solution modules
    comp_path = lean_dir / "comparator.json"
    if comp_path.is_file():
        try:
            comp = json.loads(comp_path.read_text(encoding="utf-8"))
            req_keys = {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
            extra_keys = set(comp.keys()) - req_keys - {"definition_names", "enable_nanoda"}
            if not req_keys.issubset(comp.keys()) or extra_keys:
                fail(f"comparator.json keys mismatch (missing={req_keys - set(comp.keys())}, extra={extra_keys})")
            if not isinstance(comp.get("theorem_names"), list) or not comp["theorem_names"]:
                fail("comparator.json theorem_names must be a nonempty list")
            bad_ax = set(comp.get("permitted_axioms", [])) - ALLOWED_AXIOMS
            if bad_ax:
                fail(f"comparator.json has disallowed axioms: {sorted(bad_ax)}")
            ok(f"comparator.json valid ({len(comp.get('theorem_names', []))} compared theorem(s))")

            chal_rel = comp["challenge_module"].replace(".", "/") + ".lean"
            sol_rel = comp["solution_module"].replace(".", "/") + ".lean"
            chal_path = lean_dir / chal_rel
            sol_path = lean_dir / sol_rel
            if not chal_path.is_file():
                fail(f"Missing Challenge file: lean/{chal_rel}")
            else:
                chal_bytes = chal_path.stat().st_size
                chal_lines = chal_path.read_text(encoding="utf-8").splitlines()
                if chal_bytes > 100 * 1024 or len(chal_lines) > 1000:
                    fail(f"Challenge exceeds Palomar hard cap (100 KiB / 1000 lines): {chal_bytes} B / {len(chal_lines)} lines")
                elif chal_bytes > 32 * 1024 or len(chal_lines) > 300:
                    warn(f"Challenge exceeds soft audit warning threshold (32 KiB / 300 lines): {chal_bytes} B / {len(chal_lines)} lines")
                else:
                    ok(f"Challenge size within audit targets ({len(chal_lines)} lines, {chal_bytes:,} bytes)")
                # Verify Challenge imports only allowed canonical libraries
                for idx, line in enumerate(chal_lines, 1):
                    m = re.match(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", line)
                    if m:
                        mod = m.group(1)
                        if not mod.startswith(ALLOWED_CHALLENGE_IMPORT_PREFIXES):
                            fail(f"Challenge line {idx} imports non-canonical module: {mod}")
                ok("Challenge imports only canonical Lean/Mathlib modules")
            if not sol_path.is_file():
                fail(f"Missing Solution file: lean/{sol_rel}")
            else:
                sol_code = strip_lean_comments(sol_path.read_text(encoding="utf-8"))
                if re.search(r"\bsorry\b", sol_code):
                    fail(f"Solution file lean/{sol_rel} contains `sorry`")
                else:
                    ok(f"Solution file lean/{sol_rel} present and sorry-free")
        except Exception as exc:
            fail(f"Failed parsing comparator.json: {exc}")

    # 5. Validate formalization.yaml basic structure (using PyYAML if available, else strict line checks)
    fy_path = lean_dir / "formalization.yaml"
    if fy_path.is_file():
        fy_text = fy_path.read_text(encoding="utf-8")
        if len(fy_text.encode("utf-8")) > 256 * 1024:
            fail("formalization.yaml exceeds 256 KiB cap")
        if "TEMPLATE:" in fy_text:
            fail("formalization.yaml still contains TEMPLATE: placeholders")
        try:
            import yaml  # type: ignore

            fy = yaml.safe_load(fy_text)
            proj = fy.get("project", {}) if isinstance(fy, dict) else {}
            cls = fy.get("classification", {}) if isinstance(fy, dict) else {}
            auto = fy.get("automation", {}) if isinstance(fy, dict) else {}
            rev = fy.get("review", {}) if isinstance(fy, dict) else {}
            for key in ("name", "description", "authors", "license", "responsible_maintainers"):
                if not proj.get(key):
                    fail(f"formalization.yaml missing project.{key}")
            if not cls.get("arxiv"):
                fail("formalization.yaml missing classification.arxiv")
            if not fy.get("sources"):
                fail("formalization.yaml missing sources")
            if not auto.get("methods"):
                fail("formalization.yaml missing automation.methods")
            if not rev.get("status"):
                fail("formalization.yaml missing review.status")
            ok(f"formalization.yaml parsed cleanly (license={proj.get('license')}, arxiv={cls.get('arxiv')})")
        except ImportError:
            for req in ("project:", "classification:", "sources:", "automation:", "review:"):
                if req not in fy_text:
                    fail(f"formalization.yaml missing top-level section {req}")
            ok("formalization.yaml basic structural check passed (PyYAML not installed)")
        except Exception as exc:
            fail(f"formalization.yaml YAML parse error: {exc}")

    # 6. Validate lake-manifest.json GitHub URLs and 40-char SHAs
    man_path = lean_dir / "lake-manifest.json"
    if man_path.is_file():
        man = json.loads(man_path.read_text(encoding="utf-8"))
        for pkg in man.get("packages", []):
            if pkg.get("type") == "git":
                url = pkg.get("url", "")
                rev = pkg.get("rev", "")
                if not re.match(r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+(?:\.git)?/?$", url):
                    fail(f"lake-manifest.json package {pkg.get('name')} uses non-GitHub URL: {url}")
                if not SHA_RE.fullmatch(rev):
                    fail(f"lake-manifest.json package {pkg.get('name')} rev is not a 40-char lowercase SHA: {rev}")
        ok("lake-manifest.json packages are public GitHub URLs pinned to 40-char SHAs")

    # 7. Ensure no compiled Lean artifacts are tracked outside .lake/
    try:
        tracked = subprocess.check_output(
            ["git", "-C", str(ROOT_DIR), "ls-files"], text=True
        ).splitlines()
        bad_tracked = [f for f in tracked if Path(f).suffix in COMPILED_ARTIFACT_SUFFIXES and "/.lake/" not in f]
        if bad_tracked:
            fail(f"Compiled Lean artifacts committed outside .lake/: {bad_tracked[:5]}")
        else:
            ok("No compiled Lean artifacts tracked outside .lake/")
    except Exception:
        warn("Skipped git ls-files artifact check")

    if failures:
        print(f"Palomar local preflight FAILED with {len(failures)} error(s).", file=sys.stderr)
        sys.exit(1)
    print(f"Palomar local preflight PASSED ({len(warnings)} warning(s)).")


def load_token_record(slug):
    tpath = TOKEN_DIR / f"{slug}.json"
    if not tpath.exists():
        print(f"ERROR: No local Palomar submission token found at {tpath}. Run `submit` first.", file=sys.stderr)
        sys.exit(1)
    return json.loads(tpath.read_text(encoding="utf-8")), tpath


def save_token_record(slug, record):
    TOKEN_DIR.mkdir(parents=True, exist_ok=True)
    tpath = TOKEN_DIR / f"{slug}.json"
    tpath.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    os.chmod(tpath, 0o600)
    return tpath


def run_gh(gh_args, stdin_text=None):
    proc = subprocess.run(
        ["gh", *gh_args],
        input=stdin_text,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"gh {' '.join(gh_args)} failed ({proc.returncode}): {proc.stderr.strip()}")
    return proc.stdout.strip()


def cmd_submit(args):
    """Execute Palomar's official 5-step gh write-access + secret-gist submission flow."""
    slug = args.slug
    repo = args.repo or detect_repo_slug()
    commit = args.commit or current_head_sha()
    if not SHA_RE.fullmatch(commit):
        print(f"ERROR: Commit must be a 40-char lowercase SHA, got: {commit}", file=sys.stderr)
        sys.exit(1)

    project_path = f"papers/{slug}/lean"
    comparator_path = f"{project_path}/comparator.json"
    metadata_path = f"{project_path}/formalization.yaml"

    existing_id = args.existing_id
    if not existing_id:
        reg = lookup_registration_identity(repo, project_path, comparator_path)
        if reg and reg.get("registration_id"):
            if commit in reg.get("commits", []):
                print(
                    f"ERROR: Commit {commit} is already registered under {reg['registration_id']}.",
                    file=sys.stderr,
                )
                sys.exit(1)
            existing_id = reg["registration_id"]
            print(f"Detected existing Palomar registration {existing_id}; submitting new version.")

    body = {
        "repository": repo,
        "commit": commit,
        "project_path": project_path,
        "comparator_config_path": comparator_path,
        "formalization_metadata_path": metadata_path,
        "authorization_relationship": args.authorization_relationship,
    }
    if existing_id:
        body["existing_id"] = existing_id

    if args.dry_run:
        print("[DRY RUN] Palomar submission payload:")
        print(json.dumps(body, indent=2))
        return

    print(f"Step 1/5: POST {SUBMIT_BASE}/api/submit for {repo}@{commit[:12]}...")
    status, resp = http_json("POST", f"{SUBMIT_BASE}/api/submit", payload=body)
    if status not in (200, 201, 202):
        print(f"ERROR: POST /api/submit returned HTTP {status}: {json.dumps(resp, indent=2)}", file=sys.stderr)
        sys.exit(1)

    pending_secret = resp["pending_secret"]
    challenge = resp["challenge"]
    tag_name = f"palomar-verify-{challenge}"
    gist_id = None
    tag_created = False

    try:
        print(f"Step 2/5: Creating temporary verification tag {tag_name}...")
        run_gh(["api", "-X", "POST", f"repos/{repo}/git/refs", "-f", f"ref=refs/tags/{tag_name}", "-f", f"sha={commit}"])
        tag_created = True

        print("Step 3/5: Creating temporary secret gist carrying challenge...")
        gist_payload = json.dumps({"public": False, "files": {"palomar.txt": {"content": challenge}}})
        gist_out = run_gh(["api", "-X", "POST", "gists", "--input", "-"], stdin_text=gist_payload)
        gist_id = json.loads(gist_out)["id"]

        print(f"Step 4/5: POST {SUBMIT_BASE}/api/verify...")
        vstatus, vresp = http_json(
            "POST",
            f"{SUBMIT_BASE}/api/verify",
            payload={"pending_secret": pending_secret, "gist_id": gist_id},
        )
        if vstatus not in (200, 201, 202):
            print(f"ERROR: POST /api/verify returned HTTP {vstatus}: {json.dumps(vresp, indent=2)}", file=sys.stderr)
            sys.exit(1)
    finally:
        print("Step 5/5: Cleaning up temporary verification tag and secret gist...")
        if tag_created:
            try:
                run_gh(["api", "-X", "DELETE", f"repos/{repo}/git/refs/tags/{tag_name}"])
            except Exception as exc:
                print(f"WARNING: Could not delete temporary tag {tag_name}: {exc}", file=sys.stderr)
        if gist_id:
            try:
                run_gh(["api", "-X", "DELETE", f"gists/{gist_id}"])
            except Exception as exc:
                print(f"WARNING: Could not delete temporary gist {gist_id}: {exc}", file=sys.stderr)

    submission_id = vresp["submission_id"]
    access_token = vresp["access_token"]
    tpath = save_token_record(slug, {
        "slug": slug,
        "repository": repo,
        "commit": commit,
        "project_path": project_path,
        "comparator_config_path": comparator_path,
        "submission_id": submission_id,
        "access_token": access_token,
    })

    print("=" * 60)
    print("SUBMITTED TO PALOMAR VERIFICATION QUEUE!")
    print(f"  Submission ID: {submission_id}")
    print(f"  Token saved  : {tpath.relative_to(ROOT_DIR)} (mode 0600, gitignored)")
    print("Next steps (poll at human pace — every 1-5 min):")
    print(f"  ./scripts/publish_palomar.py status {slug}")
    print(f"  ./scripts/publish_palomar.py review {slug}")
    print("NOTE: Do NOT call `register` until a human has read the private review and explicitly consented.")
    print("=" * 60)


def cmd_status(args):
    rec, _ = load_token_record(args.slug)
    status, data = http_json("GET", f"{SUBMIT_BASE}/api/submission", bearer_token=rec["access_token"])
    if status != 200:
        print(f"ERROR: GET /api/submission returned HTTP {status}: {json.dumps(data, indent=2)}", file=sys.stderr)
        sys.exit(1)
    print(json.dumps(data, indent=2))


def cmd_review(args):
    rec, _ = load_token_record(args.slug)
    status, data = http_json("GET", f"{SUBMIT_BASE}/api/review", bearer_token=rec["access_token"])
    if status == 404:
        print("Review is not ready yet (HTTP 404). Wait a few minutes and check `status` again.")
        sys.exit(2)
    if status != 200:
        print(f"ERROR: GET /api/review returned HTTP {status}: {json.dumps(data, indent=2)}", file=sys.stderr)
        sys.exit(1)
    print("=== PRIVATE PALOMAR REVIEW (DO NOT POST PUBLICLY BEFORE REGISTRATION) ===")
    print(json.dumps(data, indent=2))
    digest = data.get("review_sha256", "")
    if digest:
        print("\nIf you approve permanently publishing this repository snapshot, commit, and review:")
        print(
            f"  ./scripts/publish_palomar.py register {args.slug} "
            f"--review-sha256 {digest} --confirm-human-consent --record-id"
        )


def cmd_register(args):
    if not args.confirm_human_consent:
        print(
            "REFUSED: Per Palomar policy, registration requires explicit human review of the private "
            "editorial review and explicit consent. Pass --confirm-human-consent after reviewing.",
            file=sys.stderr,
        )
        sys.exit(1)
    rec, _ = load_token_record(args.slug)
    status, data = http_json(
        "POST",
        f"{SUBMIT_BASE}/register",
        payload={"review_sha256": args.review_sha256},
        bearer_token=rec["access_token"],
    )
    if status not in (200, 201, 202):
        print(f"ERROR: POST /register returned HTTP {status}: {json.dumps(data, indent=2)}", file=sys.stderr)
        sys.exit(1)
    print("Registration accepted by Palomar:")
    print(json.dumps(data, indent=2))
    pid = data.get("palomar_id") or data.get("id") or ""
    ver = int(data.get("version") or 1)
    if args.record_id and pid and PALOMAR_ID_RE.fullmatch(pid):
        record_palomar_id(args.slug, pid, ver)


def cmd_withdraw(args):
    rec, _ = load_token_record(args.slug)
    status, data = http_json("POST", f"{SUBMIT_BASE}/withdraw", payload={}, bearer_token=rec["access_token"])
    if status not in (200, 201, 202):
        print(f"ERROR: POST /withdraw returned HTTP {status}: {json.dumps(data, indent=2)}", file=sys.stderr)
        sys.exit(1)
    print("Submission withdrawn:")
    print(json.dumps(data, indent=2))


def record_palomar_id(slug, palomar_id, version):
    """Record a registered Palomar ID in CITATION.cff and the root README.md catalog."""
    if not PALOMAR_ID_RE.fullmatch(palomar_id):
        print(f"ERROR: Invalid Palomar ID format: {palomar_id}", file=sys.stderr)
        sys.exit(1)
    cff_path = ROOT_DIR / "papers" / slug / "CITATION.cff"
    url = f"https://palomar-registry.org/entry.html?id={palomar_id}&version={version}"
    text = cff_path.read_text(encoding="utf-8")
    if re.search(r"PALOMAR-\d{4}-\d{2}-\d{2}-\d{6}", text):
        text = re.sub(r"https://palomar-registry\.org/entry(?:\.html)?\?id=PALOMAR-[0-9-]+(?:&version=\d+)?", url, text)
        # The version label belongs in the description, outside the URL's id parameter.
        text = re.sub(
            r"^([ \t]*description:.*?)(PALOMAR-\d{4}-\d{2}-\d{2}-\d{6})(?:[ \t]+v\d+)?",
            rf"\g<1>{palomar_id} v{version}", text, flags=re.MULTILINE,
        )
    elif re.search(r"^identifiers:\s*$", text, flags=re.MULTILINE):
        entry = (
            f"  - type: url\n"
            f'    value: "{url}"\n'
            f'    description: "Palomar Registry ({palomar_id} v{version})"\n'
        )
        text = re.sub(r"^(identifiers:\s*\n)", rf"\1{entry}", text, count=1, flags=re.MULTILINE)
    else:
        entry = (
            f"identifiers:\n"
            f"  - type: url\n"
            f'    value: "{url}"\n'
            f'    description: "Palomar Registry ({palomar_id} v{version})"\n'
        )
        if re.search(r"^repository-code:", text, flags=re.MULTILINE):
            text = re.sub(r"^(repository-code:.*\n)", rf"\1{entry}", text, count=1, flags=re.MULTILINE)
        else:
            text = text.rstrip() + "\n" + entry
    cff_path.write_text(text, encoding="utf-8")

    readme_path = ROOT_DIR / "README.md"
    badge = f"[![Palomar]({DATA_BASE}/badges/{palomar_id}.svg)]({url})"
    lines = readme_path.read_text(encoding="utf-8").splitlines(keepends=True)
    updated = False
    new_lines = []
    for line in lines:
        if f"(papers/{slug}/)" in line and line.lstrip().startswith("|"):
            parts = line.rstrip("\n").split("|")
            if len(parts) >= 8:
                cell = parts[-2].strip()
                if re.search(r"\[!\[Palomar\]\([^)]+\)\]\([^)]+\)", cell):
                    cell = re.sub(r"\[!\[Palomar\]\([^)]+\)\]\([^)]+\)", badge, cell)
                elif cell in ("", "Pending", "*Pending*"):
                    cell = badge
                else:
                    cell = f"{cell} · {badge}"
                parts[-2] = f" {cell} "
                line = "|".join(parts) + "\n"
                updated = True
        new_lines.append(line)
    if updated:
        readme_path.write_text("".join(new_lines), encoding="utf-8")
    print(f"Recorded {palomar_id} v{version} in {cff_path.relative_to(ROOT_DIR)} and README.md")


def cmd_record_id(args):
    record_palomar_id(args.slug, args.palomar_id, args.version)


def main():
    parser = argparse.ArgumentParser(description="Palomar Registry helper for qmath papers.")
    sub = parser.add_subparsers(dest="command", required=True)

    p_pre = sub.add_parser("preflight", help="Run local mechanical preflight checks")
    p_pre.add_argument("slug")
    p_pre.set_defaults(func=cmd_preflight)

    p_sub = sub.add_parser("submit", help="Submit a pinned commit via Palomar's 5-step gh protocol")
    p_sub.add_argument("slug")
    p_sub.add_argument("--repo", default=None, help="GitHub owner/repo (auto-detected from origin)")
    p_sub.add_argument("--commit", default=None, help="40-char commit SHA (defaults to HEAD)")
    p_sub.add_argument("--existing-id", default=None, help="Existing PALOMAR-... ID for a new version")
    p_sub.add_argument(
        "--authorization-relationship",
        default="maintainer",
        choices=["maintainer", "approved"],
        help="Palomar authorization relationship (default: maintainer)",
    )
    p_sub.add_argument("--dry-run", action="store_true", help="Print submission payload without calling API")
    p_sub.set_defaults(func=cmd_submit)

    p_st = sub.add_parser("status", help="Poll submission verification/review status once")
    p_st.add_argument("slug")
    p_st.set_defaults(func=cmd_status)

    p_rev = sub.add_parser("review", help="Fetch private editorial review for human inspection")
    p_rev.add_argument("slug")
    p_rev.set_defaults(func=cmd_review)

    p_reg = sub.add_parser("register", help="Register after explicit human consent to the private review")
    p_reg.add_argument("slug")
    p_reg.add_argument("--review-sha256", required=True, help="Exact review_sha256 from `review`")
    p_reg.add_argument("--confirm-human-consent", action="store_true", help="Confirm human reviewed and approved public registration")
    p_reg.add_argument("--record-id", action="store_true", help="Record minted Palomar ID in CITATION.cff and README.md")
    p_reg.set_defaults(func=cmd_register)

    p_wd = sub.add_parser("withdraw", help="Withdraw an in-progress Palomar submission")
    p_wd.add_argument("slug")
    p_wd.set_defaults(func=cmd_withdraw)

    p_rec = sub.add_parser("record-id", help="Record an existing Palomar ID in CITATION.cff and README.md")
    p_rec.add_argument("slug")
    p_rec.add_argument("palomar_id")
    p_rec.add_argument("--version", type=int, default=1)
    p_rec.set_defaults(func=cmd_record_id)

    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
