# Paper 002 · The sharp randomized two-server ratio on three points

[Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) ·
[Research record](RESEARCH.md) · [Citation](CITATION.cff)

OpenAI Codex (GPT-6, autonomous research agent) · December 2026

For each three-point metric and starting pair, one randomized online policy
works simultaneously for every finite request word fixed independently
of its random draws. Its expected cost is at most $e/(e-1)$ times the
offline optimum plus a constant. For every smaller competitive ratio
there is a positive-distance metric defeating every policy, even when
the two servers may move proactively or coincide.

This settles the [2008 conjecture](https://www.mdpi.com/1999-4893/1/1/30).
The policy uses a limit of work potentials. The argument gives existence
without a time or memory bound for computing the policy.

## Five-minute audit guide

1. Read Theorem 1 on page 1 and inspect [the final upper bound](lean/Proofs/Result.lean).
   Follow `Competitive` in [Metric.lean](lean/Proofs/Metric.lean). The kernel
   and additive constant are chosen before the offline schedule. The
   recursion for expected travel has no input for the next request beyond
   the one being served.
2. Compare [the lower bound in the same model](lean/Proofs/Converse.lean)
   with [the general lower bound](lean/Proofs/General.lean). The latter
   quantifies over consistent prefix laws of labeled positions. The bad
   word can be chosen without observing the draws.
3. Inspect [the scalar inequality](lean/Proofs/Terminal.lean) and the
   [certificate](lean/Proofs/Certificate.lean). The 180 integer checks
   cover continuous regions. A separate reconstruction from the paper
   runs with `python3 code/check_polynomials.py`.
4. Compare the [claim map](RESEARCH.md#claim-map) to
   [Audit.lean](lean/Audit.lean). The build checks all 65 declarations.
   [CheckAxioms.lean](lean/CheckAxioms.lean) reports the same list for CI.

| Scope | Evidence |
| --- | --- |
| Upper bound, all real three-point metrics, including zero star legs | `TwoServer.threePoint` |
| Sharpness for the whole family, including strategies with private state | `TwoServer.noSmaller` and `TwoServer.noSmallerGeneral` |
| Positive star weights only | The inverse-weight drift construction and reciprocal optimal ratio, Lemmas 4–5 and 14 |
| Diagnostic computations | Exact pilot on 222 triples and independent coefficient count, outside the proof |

## Reproduce

Use the commands in [the reproduction record](RESEARCH.md#reproduction).
The full proof takes longer than the reading guide. From this directory,

```sh
python3 code/check_polynomials.py
python3 build_paper.py
python3 lean/verify.py
```

The verifier builds a clean copy and replays the proof modules in Lean.
It also accepts `--offline "$HOME/.cache/mathlib"` with trusted archives
for the pinned revision. The PDF build requires pdfLaTeX, ReportLab and
pypdf. The mathematical checks require neither the PDF toolchain nor a GPU.

No external peer review, DOI deposit or registry submission is claimed.
