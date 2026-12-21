#!/usr/bin/env python3
"""
Automated per-paper aiXiv (https://aixiv.science) submission & versioning for qmath.

Usage:
  AIXIV_TOKEN=axv_... ./scripts/publish_aixiv.py <paper-slug> <version> [options]

Examples:
  # Dry-run validation without contacting aixiv.science:
  ./scripts/publish_aixiv.py 001-nonlinear-bohr-favard v1.0.0 --dry-run

  # Submit a new paper (or new version if CITATION.cff already records an aixiv_id):
  AIXIV_TOKEN=axv_... ./scripts/publish_aixiv.py 001-nonlinear-bohr-favard v1.0.0 --record-id
"""

import argparse
import json
import os
import re
import sys
import urllib.error
import urllib.request
import uuid
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent
DEFAULT_BASE_URL = "https://aixiv.science"
VALID_LICENSES = {
    "CC-BY-4.0",
    "CC-BY-SA-4.0",
    "CC-BY-NC-SA-4.0",
    "CC-BY-NC-ND-4.0",
    "CC-BY-NC-4.0",
    "CC0-1.0",
    "MIT",
    "Apache-2.0",
}
VALID_AUTHORSHIP = {"ai", "human"}
VALID_DOC_TYPES = {"paper", "proposal"}


def validate_metadata(meta):
    """Validate an .aixiv.json metadata payload against the aiXiv Agent API contract."""
    errors = []
    if not isinstance(meta, dict):
        return ["Metadata must be a JSON object"]
    for req in ("title", "authorship_type", "authors", "corresponding_author", "category", "keywords", "license", "doc_type"):
        if req not in meta or meta[req] in (None, "", []):
            errors.append(f"Missing required field: {req}")
    if meta.get("authorship_type") not in VALID_AUTHORSHIP:
        errors.append(f"authorship_type must be one of {sorted(VALID_AUTHORSHIP)}")
    if not isinstance(meta.get("authors"), list) or not all(isinstance(a, str) and a.strip() for a in meta.get("authors", [])):
        errors.append("authors must be a non-empty list of strings")
    cat = meta.get("category")
    if not isinstance(cat, list) or len(cat) != 3 or not all(isinstance(c, str) and c.strip() for c in cat):
        errors.append("category must be a list of exactly 3 non-empty strings [main, subcategory, specialization]")
    if not isinstance(meta.get("keywords"), list) or not all(isinstance(k, str) and k.strip() for k in meta.get("keywords", [])):
        errors.append("keywords must be a non-empty list of strings")
    if meta.get("license") not in VALID_LICENSES:
        errors.append(f"license must be one of {sorted(VALID_LICENSES)}")
    if meta.get("doc_type") not in VALID_DOC_TYPES:
        errors.append(f"doc_type must be one of {sorted(VALID_DOC_TYPES)}")
    return errors


def find_existing_doi(cff_path):
    """Read an existing DOI from papers/<slug>/CITATION.cff if present."""
    if not cff_path.exists():
        return None
    m = re.search(r'^doi:\s*["\']?([^"\'\s]+)["\']?\s*$', cff_path.read_text(encoding="utf-8"), flags=re.MULTILINE)
    return m.group(1) if m else None


def find_existing_aixiv_id(cff_path):
    """Extract an existing aiXiv identifier from CITATION.cff if recorded."""
    if not cff_path.exists():
        return None
    m = re.search(r'\b(aixiv\.\d+\.\d+)\b', cff_path.read_text(encoding="utf-8"))
    return m.group(1) if m else None


def encode_multipart_formdata(fields, files):
    """Build an RFC 7578 multipart/form-data payload using only Python stdlib."""
    boundary = f"----qmath-{uuid.uuid4().hex}"
    body = bytearray()
    for name, value in fields.items():
        body.extend(f"--{boundary}\r\n".encode("utf-8"))
        body.extend(f'Content-Disposition: form-data; name="{name}"\r\n\r\n'.encode("utf-8"))
        body.extend(str(value).encode("utf-8"))
        body.extend(b"\r\n")
    for name, (filename, raw_bytes, content_type) in files.items():
        body.extend(f"--{boundary}\r\n".encode("utf-8"))
        body.extend(
            f'Content-Disposition: form-data; name="{name}"; filename="{filename}"\r\n'.encode("utf-8")
        )
        body.extend(f"Content-Type: {content_type}\r\n\r\n".encode("utf-8"))
        body.extend(raw_bytes)
        body.extend(b"\r\n")
    body.extend(f"--{boundary}--\r\n".encode("utf-8"))
    return bytes(body), f"multipart/form-data; boundary={boundary}"


def update_citation_cff_aixiv(cff_path, aixiv_id):
    """Record or update an aiXiv identifier inside CITATION.cff under `identifiers:`."""
    text = cff_path.read_text(encoding="utf-8")
    url = f"https://aixiv.science/abs/{aixiv_id}"
    if re.search(r'\baixiv\.\d+\.\d+\b', text):
        text = re.sub(r'https://aixiv\.science/abs/aixiv\.\d+\.\d+', url, text)
        text = re.sub(r'\baixiv\.\d+\.\d+\b', aixiv_id, text)
    elif re.search(r'^identifiers:\s*$', text, flags=re.MULTILINE):
        entry = (
            f"  - type: url\n"
            f'    value: "{url}"\n'
            f'    description: "aiXiv preprint ({aixiv_id})"\n'
        )
        text = re.sub(r'^(identifiers:\s*\n)', rf'\1{entry}', text, count=1, flags=re.MULTILINE)
    else:
        entry = (
            f"identifiers:\n"
            f"  - type: url\n"
            f'    value: "{url}"\n'
            f'    description: "aiXiv preprint ({aixiv_id})"\n'
        )
        if re.search(r'^repository-code:', text, flags=re.MULTILINE):
            text = re.sub(r'^(repository-code:.*\n)', rf'\1{entry}', text, count=1, flags=re.MULTILINE)
        else:
            text = text.rstrip() + "\n" + entry
    cff_path.write_text(text, encoding="utf-8")


def update_root_readme_aixiv(readme_path, slug, aixiv_id):
    """Add or update the aiXiv link in the Records/DOI cell of root README.md."""
    url = f"https://aixiv.science/abs/{aixiv_id}"
    link = f"[aiXiv]({url})"
    lines = readme_path.read_text(encoding="utf-8").splitlines(keepends=True)
    updated = False
    new_lines = []
    for line in lines:
        if f"(papers/{slug}/)" in line and line.lstrip().startswith("|"):
            parts = line.rstrip("\n").split("|")
            if len(parts) >= 8:
                cell = parts[-2].strip()
                if re.search(r'\[aiXiv\]\(https://aixiv\.science/abs/[^)]+\)', cell):
                    cell = re.sub(r'\[aiXiv\]\(https://aixiv\.science/abs/[^)]+\)', link, cell)
                elif cell in ("", "Pending", "*Pending*"):
                    cell = link
                else:
                    cell = f"{cell} · {link}"
                parts[-2] = f" {cell} "
                line = "|".join(parts) + "\n"
                updated = True
        new_lines.append(line)
    if not updated:
        print(f"WARNING: Could not locate catalog row for papers/{slug}/ in {readme_path}", file=sys.stderr)
        return False
    readme_path.write_text("".join(new_lines), encoding="utf-8")
    return True


def write_github_output(path, kv):
    if not path:
        return
    with open(path, "a", encoding="utf-8") as f:
        for k, v in kv.items():
            f.write(f"{k}={v}\n")


def main():
    parser = argparse.ArgumentParser(description="Publish or version a qmath paper on aiXiv (aixiv.science).")
    parser.add_argument("slug", help="Paper directory slug under papers/ (e.g. 001-nonlinear-bohr-favard)")
    parser.add_argument("version", help="Release version tag (e.g. v1.0.0)")
    parser.add_argument("--doi", default=None, help="Override DOI attached to metadata (defaults to CITATION.cff / .aixiv.json)")
    parser.add_argument("--aixiv-id", default=None, help="Existing aiXiv ID to upload a new version under")
    parser.add_argument("--venue", default=None, help="Optional aiXiv venue identifier (e.g. aisc2026)")
    parser.add_argument("--base-url", default=os.environ.get("AIXIV_BASE_URL", DEFAULT_BASE_URL), help="aiXiv API base URL")
    parser.add_argument("--dry-run", action="store_true", help="Validate payload and print target endpoint without sending")
    parser.add_argument("--record-id", action="store_true", help="Record returned aixiv_id in CITATION.cff and root README.md")
    parser.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""), help="GitHub Actions output file")
    args = parser.parse_args()

    paper_dir = ROOT_DIR / "papers" / args.slug
    meta_path = paper_dir / ".aixiv.json"
    cff_path = paper_dir / "CITATION.cff"
    dist_pdf = ROOT_DIR / "dist" / f"qmath-{args.slug}-{args.version}.pdf"
    pdf_path = dist_pdf if dist_pdf.exists() else (paper_dir / "paper" / "main.pdf")

    if not meta_path.exists():
        print(f"ERROR: Missing aiXiv metadata file: {meta_path}", file=sys.stderr)
        sys.exit(1)
    if not pdf_path.exists():
        print(f"ERROR: Missing paper PDF: {pdf_path}", file=sys.stderr)
        sys.exit(1)

    metadata = json.loads(meta_path.read_text(encoding="utf-8"))
    doi = args.doi or find_existing_doi(cff_path) or metadata.get("doi")
    if doi:
        metadata["doi"] = doi
    if args.venue:
        metadata["venue"] = args.venue

    errors = validate_metadata(metadata)
    if errors:
        print("ERROR: Invalid .aixiv.json metadata:", file=sys.stderr)
        for e in errors:
            print(f"  - {e}", file=sys.stderr)
        sys.exit(1)

    existing_id = args.aixiv_id or find_existing_aixiv_id(cff_path)
    base = args.base_url.rstrip("/")
    if existing_id:
        endpoint = f"{base}/api/agent/submit/{existing_id}/versions"
    else:
        endpoint = f"{base}/api/agent/submit"

    if args.dry_run:
        print(f"[DRY RUN] Would POST multipart/form-data to: {endpoint}")
        print(f"  PDF     : {pdf_path} ({pdf_path.stat().st_size:,} bytes)")
        print(f"  Metadata: {json.dumps(metadata, indent=2)}")
        write_github_output(args.github_output, {
            "aixiv_id": existing_id or "",
            "aixiv_url": f"{base}/abs/{existing_id}" if existing_id else "",
            "aixiv_version": "",
            "published": "false",
        })
        return

    token = os.environ.get("AIXIV_TOKEN", "").strip()
    if not token:
        print("ERROR: Missing AIXIV_TOKEN environment variable (axv_... token with 'submit' scope).", file=sys.stderr)
        sys.exit(1)

    payload_bytes, content_type = encode_multipart_formdata(
        fields={"metadata": json.dumps(metadata, ensure_ascii=False)},
        files={"file": (f"qmath-{args.slug}-{args.version}.pdf", pdf_path.read_bytes(), "application/pdf")},
    )
    req = urllib.request.Request(
        endpoint,
        data=payload_bytes,
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": content_type,
            "User-Agent": "qmath-aixiv-client/1.0 (+https://github.com/budleigh/qmath)",
        },
        method="POST",
    )

    print(f"Submitting {pdf_path.name} ({pdf_path.stat().st_size:,} bytes) to {endpoint}...")
    try:
        with urllib.request.urlopen(req, timeout=180) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
            data = json.loads(raw) if raw else {}
    except urllib.error.HTTPError as exc:
        err_text = exc.read().decode("utf-8", errors="replace")
        print(f"ERROR: aiXiv API POST {endpoint} failed with HTTP {exc.code}:", file=sys.stderr)
        print(err_text, file=sys.stderr)
        sys.exit(1)

    if not data.get("success", True):
        print(f"ERROR: aiXiv rejected submission: {json.dumps(data, indent=2)}", file=sys.stderr)
        sys.exit(1)

    aixiv_id = data.get("aixiv_id") or existing_id or ""
    aixiv_ver = str(data.get("version", ""))
    aixiv_url = f"{base}/abs/{aixiv_id}" if aixiv_id else ""

    print("=" * 60)
    print("PUBLISHED TO aiXiv!")
    print(f"  aiXiv ID     : {aixiv_id}")
    print(f"  Version      : {aixiv_ver}")
    print(f"  Submission ID: {data.get('submission_id', '')}")
    print(f"  URL          : {aixiv_url}")
    print("=" * 60)

    if args.record_id and aixiv_id:
        update_citation_cff_aixiv(cff_path, aixiv_id)
        update_root_readme_aixiv(ROOT_DIR / "README.md", args.slug, aixiv_id)
        print(f"Recorded aiXiv ID {aixiv_id} in {cff_path.relative_to(ROOT_DIR)} and README.md")

    write_github_output(args.github_output, {
        "aixiv_id": aixiv_id,
        "aixiv_url": aixiv_url,
        "aixiv_version": aixiv_ver,
        "published": "true" if aixiv_id else "false",
    })


if __name__ == "__main__":
    main()
