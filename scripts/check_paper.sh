#!/usr/bin/env bash
# Automated Stage 1/2 pre-publication quality gate for a single qmath paper.
# Usage: ./scripts/check_paper.sh <paper-slug> [--skip-lean]
# Example: ./scripts/check_paper.sh 001-nonlinear-bohr-favard

set -euo pipefail

if [[ $# -lt 1 ]]; then
  echo "Usage: $0 <paper-slug> [--skip-lean]" >&2
  exit 1
fi

SLUG="$1"
SKIP_LEAN=0
if [[ "${2:-}" == "--skip-lean" ]]; then
  SKIP_LEAN=1
fi

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PAPER_DIR="${ROOT_DIR}/papers/${SLUG}"
FAILURES=0

pass() { echo "[PASS] $1"; }
fail() { echo "[FAIL] $1" >&2; FAILURES=$((FAILURES + 1)); }

if [[ ! -d "${PAPER_DIR}" ]]; then
  echo "Error: paper directory not found: ${PAPER_DIR}" >&2
  exit 1
fi

echo "=== Pre-publication check: ${SLUG} ==="

# 1. Required files
if [[ -f "${ROOT_DIR}/LICENSE" ]]; then
  pass "Exists: repo root LICENSE"
else
  fail "Missing repo root LICENSE file (required for Palomar & SPDX licensing)"
fi

REQUIRED=(
  "README.md"
  "CITATION.cff"
  ".zenodo.json"
  "paper/main.tex"
  "paper/main.pdf"
)
for rel in "${REQUIRED[@]}"; do
  if [[ -f "${PAPER_DIR}/${rel}" ]]; then
    pass "Exists: ${rel}"
  else
    fail "Missing required file: ${rel}"
  fi
done

# 2. PDF freshness relative to main.tex
if [[ -f "${PAPER_DIR}/paper/main.tex" && -f "${PAPER_DIR}/paper/main.pdf" ]]; then
  if [[ -n "${CI:-}" ]]; then
    # On fresh git checkouts, filesystem mtimes reflect checkout order; compare last-commit timestamps instead.
    TEX_TS=$(git -C "${ROOT_DIR}" log -1 --format=%ct -- "papers/${SLUG}/paper/main.tex" 2>/dev/null || echo 0)
    PDF_TS=$(git -C "${ROOT_DIR}" log -1 --format=%ct -- "papers/${SLUG}/paper/main.pdf" 2>/dev/null || echo 0)
    if [[ "${PDF_TS}" -ge "${TEX_TS}" ]]; then
      pass "paper/main.pdf is up to date with paper/main.tex (git commit check)"
    else
      fail "paper/main.tex was modified more recently than paper/main.pdf in git history"
    fi
  else
    if [[ ! "${PAPER_DIR}/paper/main.tex" -nt "${PAPER_DIR}/paper/main.pdf" ]]; then
      pass "paper/main.pdf is up to date with paper/main.tex"
    else
      fail "paper/main.tex is newer than paper/main.pdf (recompile LaTeX first)"
    fi
  fi
fi

# 3. Validate .zenodo.json and CITATION.cff
if [[ -f "${PAPER_DIR}/.zenodo.json" ]]; then
  if python3 -c "import json, sys; d = json.load(open(sys.argv[1])); assert d.get('title') and d.get('creators')" "${PAPER_DIR}/.zenodo.json" 2>/dev/null; then
    pass ".zenodo.json is valid JSON with title and creators"
  else
    fail ".zenodo.json failed JSON or required-field validation"
  fi
fi

if [[ -f "${PAPER_DIR}/.aixiv.json" ]]; then
  if python3 "${ROOT_DIR}/scripts/publish_aixiv.py" "${SLUG}" v0.0.0 --dry-run >/dev/null 2>&1; then
    pass ".aixiv.json passed aiXiv Agent API schema validation"
  else
    fail ".aixiv.json failed aiXiv Agent API schema validation"
  fi
fi

if [[ -f "${PAPER_DIR}/CITATION.cff" ]]; then
  if grep -q '^title:' "${PAPER_DIR}/CITATION.cff" && grep -q '^authors:' "${PAPER_DIR}/CITATION.cff" && grep -q '^version:' "${PAPER_DIR}/CITATION.cff"; then
    pass "CITATION.cff contains title, authors, and version"
  else
    fail "CITATION.cff is missing required fields (title, authors, or version)"
  fi
fi

# 4. Catalog entry in root README.md
if grep -q "papers/${SLUG}/" "${ROOT_DIR}/README.md"; then
  pass "Indexed in root README.md catalog"
else
  fail "Missing entry for papers/${SLUG}/ in root README.md"
fi

# 5. Privacy, local-path, and unfinished-marker audit
LEAKS=$(grep -rnE "/Users/|/home/|TODO:|FIXME:|\bTBD\b|INSERT_|REPLACE_ME" "${PAPER_DIR}" \
  --exclude-dir=.lake \
  --exclude-dir=__pycache__ \
  --exclude="*.pdf" 2>/dev/null || true)
if [[ -z "${LEAKS}" ]]; then
  pass "No local absolute paths or unfinished markers detected"
else
  fail "Detected local paths or unfinished markers:"
  echo "${LEAKS}" >&2
fi

# 6. LaTeX intermediate clutter check
AUX_CLUTTER=$(find "${PAPER_DIR}/paper" -maxdepth 2 \( -name "*.aux" -o -name "*.log" -o -name "*.out" -o -name "*.fls" -o -name "*.fdb_latexmk" -o -name "*.blg" \) 2>/dev/null || true)
if [[ -z "${AUX_CLUTTER}" ]]; then
  pass "No stray LaTeX build intermediates in paper/"
else
  fail "Stray LaTeX intermediates found (run 'latexmk -c'):"
  echo "${AUX_CLUTTER}" >&2
fi

# 7. Lean 4 build & kernel axiom audit (if lean/ exists)
if [[ -d "${PAPER_DIR}/lean" ]]; then
  for lf in "lean-toolchain" "lake-manifest.json"; do
    if [[ -f "${PAPER_DIR}/lean/${lf}" ]]; then
      pass "Lean pin exists: lean/${lf}"
    else
      fail "Missing Lean pin: lean/${lf}"
    fi
  done

  if [[ -f "${PAPER_DIR}/lean/comparator.json" || -f "${PAPER_DIR}/lean/formalization.yaml" ]]; then
    if python3 "${ROOT_DIR}/scripts/publish_palomar.py" preflight "${SLUG}"; then
      pass "Palomar local mechanical preflight passed"
    else
      fail "Palomar local mechanical preflight failed"
    fi
  fi

  if [[ "${SKIP_LEAN}" -eq 1 ]]; then
    echo "[SKIP] Lean build, axiom audit and replay (--skip-lean)"
  elif "${ROOT_DIR}/scripts/check_lean.sh" "${PAPER_DIR}/lean"; then
    pass "Lean build, axiom audit and replay passed"
  else
    fail "Lean verification failed"
  fi
else
  fail "Missing Lean formalization"
fi

echo "========================================="
if [[ "${FAILURES}" -eq 0 ]]; then
  if [[ "${SKIP_LEAN}" -eq 1 ]]; then
    echo "Packaging checks passed for ${SLUG}. Lean checks were skipped."
  else
    echo "ALL CHECKS PASSED for ${SLUG}."
  fi
  exit 0
else
  echo "${FAILURES} CHECK(S) FAILED for ${SLUG}." >&2
  exit 1
fi
