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
For every triangle with positive star weights, the paper also identifies
the attained optimum for that particular metric. For rational distances,
including on a line, the sampler uses finite rational bounds and refines
one random draw per miss until it determines the move.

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
4. Check `leastRatio` and `numericalStrategy` in [Result.lean](lean/Proofs/Result.lean).
   The latter certifies all prefix probabilities for the same plan used in
   the cost bound. Follow [the error estimate](lean/Proofs/Coupling.lean),
   [conditional probabilities](lean/Proofs/Miss.lean) and
   [sampling proof](lean/Proofs/Sampling.lean).
5. Compare the [claim map](RESEARCH.md#claim-map) to
   [Audit.lean](lean/Audit.lean). The build checks all 91 declarations.
   [CheckAxioms.lean](lean/CheckAxioms.lean) reports the same list for CI.

| Scope | Evidence |
| --- | --- |
| Upper bound, all real three-point metrics, including zero star legs | `TwoServer.threePoint` |
| Sharpness for the whole family, including strategies with private state | `TwoServer.noSmaller` and `TwoServer.noSmallerGeneral` |
| Positive star weights only | Reciprocal optimal ratio and its approximation, Corollary 16 and Theorem 18 |
| Distinct sites at positive distance, including collinear triples | Geometric marginal estimates and exact sampling from a uniform draw, Theorems 18–19 |
| Outside the Lean proof | Python implementation, random bit source, pilot on 222 triples and independent coefficient count |

## Run the policy

Use Python 3.11 or later. The examples require only the standard library.
Sites are numbered 0, 1 and 2. The **hole** is the one unoccupied site.
Pass the three star weights, so that the distance between different sites
$i,j$ is $w_i+w_j$. To convert from distances, use
$w_i=(d(i,j)+d(i,k)-d(j,k))/2$ for distinct $i,j,k$.

From this paper's directory, inspect a 3–4–5 triangle and a line.

```sh
python3 code/marginals.py --weights 1 2 3 --hole 0 --next 0 -n 600
python3 code/marginals.py --weights 0 1/2 1/2 --hole 0 --prefix 0 --next 1 -n 120
```

The first command encloses the optimal ratio in
$[1.5453695042,1.5453695043]$. On the first request at 0, the probability
of moving the server from 1 lies in $[0.6529466791,0.6529466792]$.
The second command uses a zero leg. It reports the policy intervals only.
An unresolved miss at a fixed depth can have zero or small positive
probability. A finite estimate may even contain a negative coordinate.
Use `Sampler` to make decisions.

```sh
PYTHONPATH=code python3 -B - <<'PY'
from marginals import Sampler

policy = Sampler((1, 2, 3), hole=0)
for request in [0, 1, 1, 2, 0]:
    old = policy.hole
    new = policy.serve(request)
    print(request, "hit" if old != request else f"move {new} -> {request}")
PY
```

Hits consume no randomness. On a miss the implementation refines a
single draw at increasing depths. The rule terminates almost surely
under independent fair bits. There is no depth cutoff. Thin triangles
can be expensive, and a draw exactly at the decision threshold never
resolves. The Python code is a reference implementation of the Lean
formulas. It accepts integers, rational strings and `Fraction` values.

## Reproduce

Use the commands in [the reproduction record](RESEARCH.md#reproduction).
The full proof takes longer than the reading guide. From this directory,

```sh
python3 code/check_polynomials.py
python3 -B -m unittest discover -s code
python3 build_paper.py
python3 lean/verify.py
```

The verifier builds a clean copy and replays the proof modules in Lean.
It also accepts `--offline "$HOME/.cache/mathlib"` with trusted archives
for the pinned revision. The PDF build requires pdfLaTeX, ReportLab and
pypdf. The mathematical checks require neither the PDF toolchain nor a GPU.

No external peer review, DOI deposit or registry submission is claimed.
