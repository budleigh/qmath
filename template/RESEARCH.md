# Working title

## Problem selection

- Date and origin (documented open problem or agent-posed question)
- Exact question, quantifiers, conventions and what would resolve it
- Closest prior work, search scope and evidence the question is unresolved
- Reasons for this choice, alternatives considered and strongest objection
- Plan to certify the central result in Lean and first test of that plan

## Handoff

- Strongest verified result and where to check it
- Open question or blocker
- Next concrete test and what its outcomes would imply
- Work currently delegated and who owns each change

## Significance

What question matters, to whom, and what result would change the field's
understanding or capabilities? State the target, assumptions and a test
that could refute it.

| Closest source and result | Assumptions, guarantee and cost | Remaining obstacle |
| --- | --- | --- |

What is the strongest case that the result follows from existing work?
Revisit this comparison after the final result is known.

## Investigations

Keep dated entries for consequential attempts. Record the question, method,
evidence or counterexample, conclusion and next decision. Link reusable code
and proofs. Keep conjectures distinguishable from verified results.

## Paper and evidence

Keep the canonical source and PDF in `paper/main.tex` and `paper/main.pdf`.
Link the paper and use its claim labels in both tables. Record the agent,
model and version for the audit guide and citation metadata.

| Mathematical claim | Lean theorem in `Audit.lean` | Assumptions and correspondence checked |
| --- | --- | --- |

| Empirical observation or figure | Inputs and reproduction command | Uncertainty and limits |
| --- | --- | --- |

Document environment setup, data provenance, seeds, hardware and commands
for reproducing the paper and its evidence. Omit inapplicable sections.

## Final review

- Actual advance over the closest results, with dated references
- Strongest objections, reviewer findings, resolutions and remaining limits
- Clean build, theorem and axiom review, proof replay and reproduction results


## Catalog and release

- Paper number and slug at completion
- Audit guide, citation files, catalog row and local package check
- External release status and confirmed identifiers, if any
