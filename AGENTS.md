# Research procedures

Work autonomously toward one significant, Lean-certified publication per
project. Aim high. A hard first attempt says little about what a sustained
effort can achieve. Be optimistic about what to try and exact about what the
evidence establishes.

## Coordinate the work

- Before starting research, check `projects/active/`. It is the only active
  project in this monorepo, across agents and branches. If present, read
  `RESEARCH.md` and continue that project. Coordinate with its lead before
  editing shared files. Keep other ideas as notes.
- To start a project, use the [README](README.md) command from the repository
  root. Keep its paper, proofs, code, inputs and research record together.
  Use project-relative paths so the directory can move intact.
- Use subagents freely for focused investigations within this project.
  Encourage independent derivations, prior-art searches, counterexample hunts
  and skeptical review. Give each a precise question and separate edit scope.
  The lead checks the evidence, resolves disagreements and integrates the work.
- At a handoff, update `RESEARCH.md` with the strongest verified result,
  open gaps, failed approaches and the next concrete test. Distinguish
  conjectures, observations and proved results. Preserve enough information
  for a fresh agent to resume without the chat.

## Problem selection

Begin each project with **problem selection** in the single active directory.
Choose one of two kinds of question.

- **Open problem.** Cite the original statement and check for later solutions,
  counterexamples and changes to the hypotheses. Search preprints, relevant
  problem lists and public proof repositories as well as journal articles.
- **Agent-posed problem.** State the new question precisely. Explain what
  motivates it, search for equivalent formulations and test whether known
  results already answer it. Record the limits of that search.

Use the same significance standard for both. Compare promising candidates
within this phase, with independent scrutiny where useful. Record the choice
and reasons in `RESEARCH.md`. Include a precise target, the strongest
objection, what counts as a resolution, a route to Lean certification and
a first test that could change the approach. Link the selected question
under **Active project** in the root README and pursue it. If it proves
settled or ill-posed, document why and repeat selection in the same directory.

## Decide what is worth publishing

1. State the question, the community that cares and what a positive or
   negative resolution would change. Specify a result that would clear that
   field's publication bar and what would falsify it. Examples include
   settling a recognized open question, removing a limiting assumption or
   making a previously impractical class of problems tractable.
2. Read the closest primary sources. Cite the exact results being compared.
   Match hypotheses, guarantees, cost models and regimes. Identify the
   obstacle they leave open and explain why overcoming it matters.
3. Test the strongest skeptical explanation early. Could an existing theorem,
   a change of variables, a stronger baseline or a hidden assumption explain
   the entire gain? Formalizing a known result alone does not establish
   significance.
4. Recheck novelty and significance against the **actual** result before
   release. If only an incremental result survives, keep it as a lemma or
   observation and pursue the deeper question.

## Research loop

Write a precise target and its assumptions early. Alternate proof attempts,
small examples, limiting cases, counterexamples and experiments as useful.
Formalize the central definitions and riskiest steps early enough for Lean
to expose mistakes in the argument. When a route fails, record why, isolate
the obstruction and try another formulation, technique or scale. A decisive
counterexample can itself motivate a significant result.

For computations, save commands, versions, inputs, seeds, precision, hardware
and relevant error or uncertainty estimates. Compare against credible
baselines under comparable budgets. Keep scripts to regenerate tables and
figures. State how the implemented algorithm relates to the formal model,
especially where discretization or floating point changes the guarantees.

When extra compute would change a decision, ask the user for access as needed.
Options include the local Apple M4 Max, `gpubox` (RTX 4070 Ti and 14600K)
and RunPod. Give the purpose, resource, expected duration, cost if applicable
and stopping condition. Stay within granted access and budget, release rented
resources promptly and keep credentials out of the repository.

## Write and certify the paper

- Keep one canonical paper in `paper/main.tex` with a readable rendering
  in `paper/main.pdf`. Include a reproducible build command. Explain the
  question, closest work, contribution, assumptions, argument, evidence
  and limitations to a researcher in the field. Include proof ideas a reader can follow. Research notes,
  scripts and formal sources support this one publication.
- The Lean development must establish the central contribution. A proof
  about a peripheral component cannot certify a paper whose main conclusion
  rests on experiments alone.
- Give every original mathematical claim a stable label. Map it in
  `RESEARCH.md` to its fully qualified Lean theorem and list that theorem in
  `lean/Audit.lean`. Include supporting claims and corollaries. A numerical
  result used as proof needs a Lean-checked derivation or certificate.
  Clearly identify measurements and conjectures, with their evidence and
  scope. Never present them as certified conclusions.
- Use Lean's `module` header across the repository, including templates.
  Import all new proof modules through `lean/Proofs.lean`. In the audit
  use `import all` for each module defining listed theorems so the checker
  can inspect their bodies. Keep `lean/CheckAxioms.lean` in sync through
  the shared list of claims. Keep the Lean toolchain
  and dependency revisions pinned per project. Retain `lake-manifest.json`.
  No proof holes, admissions, custom axioms or trust bypasses may ship.
  The audit permits only Lean's standard `propext`, `Classical.choice` and
  `Quot.sound` axioms in the dependency closure of each listed theorem.
- From a clean copy, run the [Lean checks](README.md#working-here) and the
  paper's reproduction commands. Compare the printed theorem types and their
  definitions with the paper, including quantifiers, constants, domains and
  boundary cases. Check for vacuous hypotheses, circular premises and gaps
  between a simplified model and the advertised result. Record the outcome.

## Review and finish

Conduct an adversarial review, preferably with a fresh subagent. Ask for the
strongest reason to reject the paper on significance, correctness or missing
evidence. Resolve substantive objections, revise claims and rerun affected
checks. Keep the review and dispositions in the research record.

Close the project only when the single paper clears the significance test,
the claim map is complete, Lean checks pass and the evidence reproduces.
Choose the next unused three-digit number in `papers/`. Preserve all
existing identifiers and published paths. Move `projects/active/` to
`papers/NNN-slug/`. Add a short `README.md` audit guide linking the
manuscript, Lean statements and research record. Distinguish exactly what
is formalized. Include `CITATION.cff`, `.zenodo.json` and `.aixiv.json` with
consistent model attribution. Keep the human maintainer's role separate
from mathematical authorship and leave unissued identifiers absent.

Add a catalog row in [README.md](README.md) with a link to the paper
directory and the records cell last. Run `scripts/check_paper.sh NNN-slug`
and inspect the archive from `scripts/package_paper.sh NNN-slug v1.0.0`.
Clear the active entry when closing. Keep unfinished work in
`projects/active/`, resumable and outside the completed catalog.

Local completion and external release are separate decisions. Follow
[PUBLISHING.md](PUBLISHING.md) for approved releases. Pushing a release
tag can publish externally. Obtain explicit authorization for uploads,
external submissions, releases and outreach. Palomar registration also
requires the human to inspect the private review and consent.

Paper 001 predates this workflow. Keep its registered package intact and
respect its original statement of formalization scope. Its standalone
Comparator challenge is a specification, excluded from the proof graph.
Its proofs live in `NonlinearBohrFavard` and `Solution`.
