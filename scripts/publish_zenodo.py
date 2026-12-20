#!/usr/bin/env python3
"""
Automated per-paper Zenodo archival and DOI recording for the qmath monorepo.

Usage:
  ZENODO_TOKEN=... ./scripts/publish_zenodo.py <paper-slug> <version> [options]

Examples:
  # Publish v1.0.0 and record the minted DOI in CITATION.cff and README.md:
  ZENODO_TOKEN=... ./scripts/publish_zenodo.py 001-nonlinear-bohr-favard v1.0.0 --record-doi

  # Create an unpublished draft to inspect in the Zenodo UI first:
  ZENODO_TOKEN=... ./scripts/publish_zenodo.py 001-nonlinear-bohr-favard v1.0.0 --draft

  # Dry-run against Zenodo Sandbox (https://sandbox.zenodo.org):
  ZENODO_SANDBOX_TOKEN=... ./scripts/publish_zenodo.py 001-nonlinear-bohr-favard v1.0.0 --sandbox
"""

import argparse
import json
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

ROOT_DIR = Path(__file__).resolve().parent.parent


def api_request(method, url, token, json_body=None, raw_bytes=None, content_type=None):
    """Execute an authenticated HTTP request against the Zenodo REST API."""
    headers = {"Authorization": f"Bearer {token}"}
    data = None
    if json_body is not None:
        data = json.dumps(json_body).encode("utf-8")
        headers["Content-Type"] = "application/json"
    elif raw_bytes is not None:
        data = raw_bytes
        headers["Content-Type"] = content_type or "application/octet-stream"

    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=180) as resp:
            body = resp.read()
            if not body:
                return resp.status, {}
            return resp.status, json.loads(body.decode("utf-8"))
    except urllib.error.HTTPError as exc:
        err_text = exc.read().decode("utf-8", errors="replace")
        print(f"ERROR: Zenodo API {method} {url} failed with HTTP {exc.code}:", file=sys.stderr)
        print(err_text, file=sys.stderr)
        sys.exit(1)


def find_existing_record_id(cff_path):
    """Extract an existing Zenodo record ID from CITATION.cff if a Zenodo DOI is present."""
    if not cff_path.exists():
        return None
    text = cff_path.read_text(encoding="utf-8")
    m = re.search(r'^doi:\s*["\']?10\.5281/zenodo\.(\d+)["\']?\s*$', text, flags=re.MULTILINE)
    return m.group(1) if m else None


def update_citation_cff(cff_path, doi, version_clean):
    """Update version and insert/update the Zenodo DOI in papers/<slug>/CITATION.cff."""
    text = cff_path.read_text(encoding="utf-8")
    if re.search(r"^version:", text, flags=re.MULTILINE):
        text = re.sub(r'^version:.*$', f'version: "{version_clean}"', text, count=1, flags=re.MULTILINE)
    if re.search(r"^doi:", text, flags=re.MULTILINE):
        text = re.sub(r'^doi:.*$', f'doi: "{doi}"', text, count=1, flags=re.MULTILINE)
    else:
        # Insert right after version: (or date-released:)
        if re.search(r"^date-released:.*$", text, flags=re.MULTILINE):
            text = re.sub(
                r"^(date-released:.*)$",
                rf'\1\ndoi: "{doi}"',
                text,
                count=1,
                flags=re.MULTILINE,
            )
        else:
            text = text.rstrip() + f'\ndoi: "{doi}"\n'
    cff_path.write_text(text, encoding="utf-8")


def update_root_readme(readme_path, slug, doi):
    """Update or insert the Zenodo DOI badge for papers/<slug>/ in the root README.md catalog table
    without clobbering co-located aiXiv or Palomar badges in the same cell."""
    badge = f"[![DOI](https://zenodo.org/badge/DOI/{doi}.svg)](https://doi.org/{doi})"
    lines = readme_path.read_text(encoding="utf-8").splitlines(keepends=True)
    updated = False
    new_lines = []
    for line in lines:
        if f"(papers/{slug}/)" in line and line.lstrip().startswith("|"):
            parts = line.rstrip("\n").split("|")
            if len(parts) >= 8:
                cell = parts[-2].strip()
                if re.search(r"\[!\[DOI\]\([^)]+\)\]\([^)]+\)", cell):
                    cell = re.sub(r"\[!\[DOI\]\([^)]+\)\]\([^)]+\)", badge, cell)
                elif cell in ("", "Pending", "*Pending*"):
                    cell = badge
                else:
                    cell = f"{badge} · {cell}"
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
    """Write outputs for GitHub Actions if GITHUB_OUTPUT is set."""
    if not path:
        return
    with open(path, "a", encoding="utf-8") as f:
        for k, v in kv.items():
            f.write(f"{k}={v}\n")


def main():
    parser = argparse.ArgumentParser(description="Publish a single qmath paper to Zenodo via REST API.")
    parser.add_argument("slug", help="Paper directory slug under papers/ (e.g. 001-nonlinear-bohr-favard)")
    parser.add_argument("version", help="Release version tag (e.g. v1.0.0)")
    parser.add_argument("--sandbox", action="store_true", help="Target https://sandbox.zenodo.org instead of production")
    parser.add_argument("--draft", action="store_true", help="Upload files & metadata as a draft without publishing")
    parser.add_argument("--record-doi", action="store_true", help="Write minted DOI back to CITATION.cff and README.md")
    parser.add_argument("--parent-id", default=None, help="Existing Zenodo record ID to create a new version from")
    parser.add_argument("--github-output", default=os.environ.get("GITHUB_OUTPUT", ""), help="GitHub Actions output file")
    args = parser.parse_args()

    paper_dir = ROOT_DIR / "papers" / args.slug
    meta_path = paper_dir / ".zenodo.json"
    cff_path = paper_dir / "CITATION.cff"
    dist_dir = ROOT_DIR / "dist"
    pdf_path = dist_dir / f"qmath-{args.slug}-{args.version}.pdf"
    zip_path = dist_dir / f"qmath-{args.slug}-{args.version}.zip"

    for p in [meta_path, pdf_path, zip_path]:
        if not p.exists():
            print(f"ERROR: Required file not found: {p}", file=sys.stderr)
            print(f"Run `./scripts/package_paper.sh {args.slug} {args.version}` first.", file=sys.stderr)
            sys.exit(1)

    if args.sandbox:
        base_url = "https://sandbox.zenodo.org/api"
        token = os.environ.get("ZENODO_SANDBOX_TOKEN") or os.environ.get("ZENODO_TOKEN")
    else:
        base_url = "https://zenodo.org/api"
        token = os.environ.get("ZENODO_TOKEN")

    if not token:
        env_name = "ZENODO_SANDBOX_TOKEN (or ZENODO_TOKEN)" if args.sandbox else "ZENODO_TOKEN"
        print(f"ERROR: Missing {env_name} environment variable.", file=sys.stderr)
        sys.exit(1)

    version_clean = args.version.lstrip("v")
    metadata = json.loads(meta_path.read_text(encoding="utf-8"))
    metadata["version"] = version_clean
    metadata.setdefault("access_right", "open")

    parent_id = args.parent_id
    if parent_id is None and not args.sandbox:
        parent_id = find_existing_record_id(cff_path)

    # 1. Create a new deposition (or new version of an existing published record)
    if parent_id:
        print(f"Creating new Zenodo version from existing record {parent_id}...")
        _, nv = api_request("POST", f"{base_url}/deposit/depositions/{parent_id}/actions/newversion", token)
        latest_draft_url = nv.get("links", {}).get("latest_draft")
        if not latest_draft_url:
            print("ERROR: Zenodo newversion response did not include links.latest_draft", file=sys.stderr)
            sys.exit(1)
        _, dep = api_request("GET", latest_draft_url, token)
        dep_id = dep["id"]
        # Clear inherited files before uploading new version artifacts
        _, old_files = api_request("GET", f"{base_url}/deposit/depositions/{dep_id}/files", token)
        for fobj in old_files:
            fid = fobj["id"]
            print(f"Removing inherited file from draft: {fobj.get('filename', fid)}")
            api_request("DELETE", f"{base_url}/deposit/depositions/{dep_id}/files/{fid}", token)
    else:
        print(f"Creating fresh Zenodo deposition on {base_url}...")
        _, dep = api_request("POST", f"{base_url}/deposit/depositions", token, json_body={})
        dep_id = dep["id"]

    bucket_url = dep["links"]["bucket"]
    print(f"Created draft deposition ID: {dep_id}")

    # 2. Upload standalone PDF first (for inline preview), then clean ZIP archive
    for fpath in [pdf_path, zip_path]:
        fname = urllib.parse.quote(fpath.name)
        raw = fpath.read_bytes()
        print(f"Uploading {fpath.name} ({len(raw):,} bytes)...")
        api_request("PUT", f"{bucket_url}/{fname}", token, raw_bytes=raw)

    # 3. Set deposition metadata from .zenodo.json
    print("Updating deposition metadata...")
    _, updated = api_request(
        "PUT",
        f"{base_url}/deposit/depositions/{dep_id}",
        token,
        json_body={"metadata": metadata},
    )

    if args.draft:
        draft_url = updated.get("links", {}).get("html", f"{base_url.removesuffix('/api')}/uploads/{dep_id}")
        print(f"Draft ready (not published because --draft was set): {draft_url}")
        write_github_output(args.github_output, {
            "record_id": str(dep_id),
            "doi": "",
            "conceptdoi": "",
            "record_url": draft_url,
            "published": "false",
        })
        return

    # 4. Publish and mint permanent DOI
    print(f"Publishing deposition {dep_id}...")
    _, pub = api_request("POST", f"{base_url}/deposit/depositions/{dep_id}/actions/publish", token)
    doi = pub.get("doi") or pub.get("metadata", {}).get("doi", "")
    conceptdoi = pub.get("conceptdoi", "")
    record_url = pub.get("links", {}).get("record_html") or f"https://doi.org/{doi}"

    print("=" * 60)
    print(f"PUBLISHED TO ZENODO!")
    print(f"  Record ID  : {pub.get('id', dep_id)}")
    print(f"  Version DOI: {doi}")
    print(f"  Concept DOI: {conceptdoi}")
    print(f"  URL        : {record_url}")
    print("=" * 60)

    if args.record_doi and not args.sandbox and doi:
        update_citation_cff(cff_path, doi, version_clean)
        update_root_readme(ROOT_DIR / "README.md", args.slug, doi)
        print(f"Recorded DOI {doi} in {cff_path.relative_to(ROOT_DIR)} and README.md")

    write_github_output(args.github_output, {
        "record_id": str(pub.get("id", dep_id)),
        "doi": doi,
        "conceptdoi": conceptdoi,
        "record_url": record_url,
        "published": "true",
    })


if __name__ == "__main__":
    main()
