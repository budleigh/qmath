#!/usr/bin/env bash
# Package a single self-contained paper from papers/<slug> into dist/ for Zenodo or arXiv.
# Usage: ./scripts/package_paper.sh <slug> [version]
# Example: ./scripts/package_paper.sh 001-nonlinear-bohr-favard v1.0.0

set -euo pipefail

if [[ $# -lt 1 ]]; then
  echo "Usage: $0 <paper-slug> [version]" >&2
  exit 1
fi

SLUG="$1"
VERSION="${2:-v1.0.0}"
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PAPER_DIR="${ROOT_DIR}/papers/${SLUG}"
DIST_DIR="${ROOT_DIR}/dist"

if [[ ! -d "${PAPER_DIR}" ]]; then
  echo "Error: paper directory not found: ${PAPER_DIR}" >&2
  exit 1
fi

mkdir -p "${DIST_DIR}"

ZIP_PATH="${DIST_DIR}/qmath-${SLUG}-${VERSION}.zip"
PDF_PATH="${DIST_DIR}/qmath-${SLUG}-${VERSION}.pdf"

rm -f "${ZIP_PATH}" "${PDF_PATH}"

if [[ -f "${PAPER_DIR}/paper/main.pdf" ]]; then
  cp "${PAPER_DIR}/paper/main.pdf" "${PDF_PATH}"
fi

(
  cd "${ROOT_DIR}/papers"
  zip -r -q "${ZIP_PATH}" "${SLUG}" \
    -x "${SLUG}/lean/.lake/*" \
    -x "*/__pycache__/*" \
    -x "*.aux" -x "*.log" -x "*.out" -x "*.fls" -x "*.fdb_latexmk" -x "*.blg" -x "*.DS_Store"
)

echo "Created Zenodo/release artifacts:"
ls -lh "${ZIP_PATH}" "${PDF_PATH}" 2>/dev/null || ls -lh "${ZIP_PATH}"
