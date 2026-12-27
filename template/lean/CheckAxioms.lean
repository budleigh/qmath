module

import Audit
import Proofs

open Lean

-- Share the audited list with the qmath command-line verification gate.
run_cmd do
  if publicationClaims.isEmpty then throwError "Empty publication audit"
  for name in publicationClaims do
    unless (← getEnv).contains name do throwError "Missing theorem {name}"
    let axioms ← collectAxioms name
    logInfo m!"'{name}' depends on axioms: {axioms}"
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on disallowed axiom {ax}"
