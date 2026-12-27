#!/usr/bin/env bash
# Shared by local verification, pull requests and the release gate.
set -euo pipefail
cd "${1:?usage: check_lean.sh <paper-lean-directory>}"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

for file in lean-toolchain lake-manifest.json CheckAxioms.lean; do
  if [[ ! -s "$file" ]]; then
    echo "Missing $file in $PWD" >&2
    exit 1
  fi
done

if [[ -f Proofs.lean ]]; then
  [[ -s Audit.lean ]] || { echo "Missing Audit.lean" >&2; exit 1; }
  # Each polynomial certificate fits in memory on its own.
  for cell in Proofs/Cells*.lean; do
    [[ -f "$cell" ]] || continue
    module="${cell%.lean}"
    lake build "${module//\//.}"
  done
  lake build Proofs
  replay=(Proofs)
elif [[ -f NonlinearBohrFavard.lean && -f Solution.lean ]]; then
  # The archived Comparator challenge is an independent statement of the targets.
  replay=(NonlinearBohrFavard Solution)
else
  echo "No recognized Lean proof entry point in $PWD" >&2
  exit 1
fi

lake build
output=$(lake env lean CheckAxioms.lean)
printf '%s\n' "$output"
python3 -c '
import re, sys
lines = re.findall(r"\x27([^\x27]+)\x27\s+depends on axioms:\s*\[([^\]]*)\]", sys.stdin.read())
if not lines:
    sys.exit("Missing axiom audit output")
for name, body in lines:
    axioms = set(filter(None, map(str.strip, body.split(","))))
    extra = axioms - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        sys.exit(f"{name} depends on disallowed axioms {sorted(extra)}")
print(f"Checked the axioms of {len(lines)} declarations.")
' <<< "$output"
lake env leanchecker -v "${replay[@]}"
