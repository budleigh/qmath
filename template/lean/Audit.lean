module

public import Lean
import all Proofs
-- Add an "import all Proofs.Name" for each module defining audited theorems.

open Lean

-- List each theorem in the claim map, in paper order. Use two backticks
-- before each fully qualified name so Lean resolves it at elaboration time.
public meta def publicationClaims : List Name := [
  -- ``Example.mainResult
]

run_cmd do
  if publicationClaims.isEmpty then
    throwError "No publication theorems listed in Audit.lean"
  for name in publicationClaims do
    let some (.thmInfo thm) := (← getEnv).find? name
      | throwError "{name} is not a theorem"
    let axioms ← collectAxioms name
    logInfo m!"{name} : {thm.type}\nAxioms: {axioms}"
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on disallowed axiom {ax}"
