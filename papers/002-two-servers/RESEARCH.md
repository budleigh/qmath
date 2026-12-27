# Two servers on three points

**Result.** The conjecture holds. Read [the paper](paper/main.pdf)
or its [source](paper/main.tex). The Lean statements are
[`TwoServer.threePoint`](lean/Proofs/Result.lean),
[`TwoServer.noSmaller`](lean/Proofs/Converse.lean) and
[`TwoServer.noSmallerGeneral`](lean/Proofs/General.lean).
The sharp constant is uniform over triangles. The policy and the additive
constant may depend on the metric and starting pair. Verification details,
the [claim map](#claim-map) and [reproduction commands](#reproduction)
follow the selection record.

## Problem selection

**Selected 2026-12-26 · Documented open problem.** Resolve the conjecture of
[Bein, Iwama and Kawahara (2008), §§1–2](https://www.mdpi.com/1999-4893/1/1/30).
Two servers occupy two of three sites. Each request must be served immediately
by a server at the requested site. The cost is total distance traveled.

For every three-point metric and starting pair, does there exist a randomized
online policy and a finite constant $B$ such that for **every** finite request
sequence $σ$ fixed independently of the random bits,

$$
\mathbb{E}[\mathrm{cost}(σ)] \le \frac{e}{e-1}\,\mathrm{OPT}(σ) + B \; ?
$$

The policy knows the metric. It cannot know the horizon or future requests.
The offline comparator starts with the same servers and knows the entire
sequence. The constant may depend on the metric and start. Include arbitrary
real distances, unbounded aspect ratios and collinear triples.

**Why choose this question?** It isolates how randomization and geometry
interact in the smallest nontrivial two-server space. A positive answer
would match the limiting lower bound and determine the sharp uniform ratio.
A negative answer needs a metric on which every policy fails, allowing for
the additive constant. Failure of one potential, an improved decimal bound
or completion of a finite grid would leave the question open.

| Primary source | What it establishes | What is missing |
| --- | --- | --- |
| [Karlin et al., §4, Thms. 9–10](https://courses.csail.mit.edu/6.895/fall03/handouts/papers/karlin.pdf#page=7) | Isosceles instances give the limiting obstruction. Theorem 10 gives the benchmark fraction 1652/1069. | A single bound covering all shapes. |
| [Bein, Iwama and Kawahara, Lemma 1 and §§4–5](https://www.mdpi.com/1999-4893/1/1/30) | A special collinear family and a reported 1.5897 upper bound from a numerical covering argument. | The conjectured $e/(e-1) ≈ 1.5819767$ for the full continuum. |

**Prior-art check.** On 2026-12-26 the lead and independent reviewers
searched papers, preprints and indexed repositories for the authors, the
constants, randomized two-server triangles, three-point metrics and weighted
paging with two slots and three pages. No resolution surfaced. The stronger
lower bound for four or more points discussed in the 2008 paper does not
apply. The final review below revisited related formulations after the proof.

**Selection decisions.** The pilot gave priority to a sharp open question
with informative finite tests and a plausible general proof over a search
for a small numerical improvement.

- The [5×5 complete-pivoting conjecture](https://arxiv.org/pdf/2602.20390#page=8)
  looked open even in a [December local analysis](https://sarveshkapre.com/papers/joint-pivot-growth/).
  An independent review found [Ma and Wu's global solution claim and certificates](https://github.com/hkjtsgmc79-boop/rho5-proof).
  We did not verify their proof. A competing global result makes novelty too
  uncertain, even though their Lean theorem still has hypotheses.
- We also screened the optimal exponent for predetermined gradient steps on
  smooth convex objectives. [Jeong and Hong](https://arxiv.org/abs/2611.30100)
  already report a matching lower bound up to constants.
- The strongest objection to the selected approach is that fixed triangles
  already admit computational analyses. The new result must survive
  arbitrarily thin triangles, where the lower bound becomes tight.

## Research path

The [pilot notes](approach.md) record the initial hypotheses. The first test
was whether the linear balance equations on a small work graph ever yielded
a negative probability, lost mass outside the request, or violated the
credit inequality for a single comparator transition. Any such case would
have forced a revision of the proposed policy.

The [exact probe](code/probe.py) passed on all 220 sorted triples of
integers from 1 through 10 and two long triangles, $(1,1,99)$ and $(1,2,100)$.
This covers 4,778 states counted separately by instance. The largest tested
coefficient was about 1.580460083095 at $(1,2,100)$. The experiment uses
rational arithmetic with rounding only for display, has no statistical
interpretation and omits zero weights. On weights $(1,2,3)$ a 12-state
table recovers the known $1652/1069$ benchmark. A separate reviewer
reproduced the sample and table at selection.

Three obstacles determined the subsequent proof.

- Finite work graphs can grow as aspect ratios increase. The policy still
  needs to exist over arbitrary reals. We averaged terminal coordinates over
  independent suffixes with inverse-weight probabilities. Preservation of
  pointwise meets supplies supermodularity. A common limit of centered
  Cesàro averages gives a potential with constant drift.
- The hard estimate concerns arbitrarily many alternating light-site
  requests. Testing the drift at one start or truncating the number of
  alternations cannot establish a uniform lower bound. Comparison on all
  six intervals avoids estimating a stationary law. The first three periods
  are handled exactly and a rational inequality bounds all remaining
  periods. The final polynomial proof has no rounding or solver tolerance.
- The inverse-weight formula is undefined for a zero leg. The proof keeps a
  continuous additive bound and takes a single limit of prefix marginals,
  constructing the conditional kernel only afterwards. Passing limits
  through the miss probabilities directly would involve division by zero.

The lower bound uses the same drift. The averaging argument can choose
the entire bad input before play from the policy's probability laws. It
does not need to observe random choices. Solving the isosceles recurrence
yields a witness against each smaller candidate ratio.

## Claim map

All names below are in the namespace `TwoServer`. Each label refers to
the single paper. The [audit](lean/Audit.lean) checks the transitive axioms
of the named theorems and prints the types. Local algebra and private helper
lemmas are included in those proof terms.

| Paper | Fully qualified Lean declarations |
| --- | --- |
| Theorem 1, upper bound (§9) | `TwoServer.threePoint`, `TwoServer.starUpper`, `TwoServer.speedFloor` |
| Theorem 1, lower bound (§10) | `TwoServer.noSmaller`, `TwoServer.noSmallerGeneral`, `TwoServer.slowStar`, `TwoServer.sharp` |
| Lemma 2, metric, comparator and both directions of the hole representation | `TwoServer.Metric3.star`, `TwoServer.dominate`, `TwoServer.lift_trace`, `TwoServer.metric_of_star` |
| Lemma 3, realization, expectation and (1) | `TwoServer.Online.Valid.kernel_next`, `TwoServer.Online.Valid.expected_eq_cost`, `TwoServer.expectedTravel_kernel`, `TwoServer.Potential.cost_identity` |
| Lemma 3, reverse direction for arbitrary legal kernels | `TwoServer.Legal.valid`, `TwoServer.Legal.marginal_cost`, `TwoServer.Competitive.feasible` |
| Lemma 4, work updates and shape preservation | `TwoServer.Admissible.le_update`, `TwoServer.Admissible.updated`, `TwoServer.update_twice`, `TwoServer.update_inf`, `TwoServer.Horizon.horizon_shape`, `TwoServer.Horizon.Shape.cross` |
| Lemma 4, limit and (2) | `TwoServer.Horizon.drift_diff_tendsto`, `TwoServer.Horizon.drift_limit`, `TwoServer.existsPotential` |
| Lemma 5, (3)–(4) | `TwoServer.Potential.valid`, `TwoServer.Potential.feasible` |
| Lemma 6, passage to boundary weights | `TwoServer.Online.extend`, `TwoServer.fromSpeed` |
| Lemma 7, scaling, ready set and comparison | `TwoServer.Admissible.ready_update`, `TwoServer.HasSub.compare`, `TwoServer.speed_lower` |
| Lemma 8, chart transitions and (5) | `TwoServer.Charts.hasSub` |
| Lemma 9, (6)–(9) and construction of the comparison function | `TwoServer.ordered_from_ramp`, `TwoServer.driftBound` |
| Lemma 10, (10) and endpoint adjustment | `TwoServer.Alternation.full_eq`, `TwoServer.Alternation.first`, `TwoServer.Alternation.nonneg`, `TwoServer.Alternation.step`, `TwoServer.Alternation.lower_endpoint`, `TwoServer.Alternation.adjusted_nonneg`, `TwoServer.Alternation.terminal` |
| Lemma 11, (12) | `TwoServer.exp_bound` |
| Lemma 12, clearing denominators and deriving (11) | `TwoServer.finish`, `TwoServer.endCondition` |
| Lemma 13, coefficient test (13), coverage and interpolation | `TwoServer.exp_bracket`, `TwoServer.Poly.checked`, `TwoServer.Poly.ofLeaves`, `TwoServer.Poly.test_affine`, `TwoServer.Poly.ofCones`, `TwoServer.Poly.certified` |
| Lemma 14, motion laws, miss probabilities and expected increments | `TwoServer.Motion.total`, `TwoServer.Motion.miss_total`, `TwoServer.Motion.increment` |
| Lemma 14, traceback, prefix adversary and necessity | `TwoServer.Potential.necessaryCost`, `TwoServer.Potential.necessary`, `TwoServer.CompetitiveGeneral.necessary` |
| Lemma 15, (14) | `TwoServer.Isosceles.speed` |
| Pilot only, integer flow test and 3–4–5 instance | `TwoServer.telescope`, `TwoServer.Triangle345.startsAt`, `TwoServer.Triangle345.valid`, `TwoServer.Triangle345.bounds`, `TwoServer.Triangle345.allTraces` |

The pilot theorem `TwoServer.Triangle345.allTraces` bounds the
integer flow cost (mass scale 3207) by $4956\,\mathrm{offline}+8059$ for every start and serving trace.
The pilot table checks a particular instance. The proof of Theorem 1
does not assume that table, the Python probe or an empirical speed bound.
In particular, [the final certificate](lean/Proofs/Certificate.lean)
discharges the finite hypotheses of `Poly.checked` using the 30 cell proofs.

## Adversarial review

**Novelty and scope, 2026-12-26.** The independent literature review
looked for an equivalent result under linear programs, work functions,
knowledge states, two-slot weighted paging, independent requests and
randomized server algorithms. It revisited the constants, source authors,
preprints, indexed proof repositories and [the online algorithms problem
collection](https://prove2.me/collections/online-algorithms). We found no
existing resolution of the universal upper bound.

- [Bein, Iwama and Kawahara](https://www.mdpi.com/1999-4893/1/1/30)
  state the conjecture in §1. Their Lemma 1 gives an upper bound on
  $\Delta(1,n,n+1)$. Section 3 already relates work offsets and
  distributions and uses geometric powers. Section 4 reports 1.5897.
  The contribution here is the exact guarantee for every triple.
- [Lund and Reingold](https://dblp.org/rec/conf/soda/LundR94) treat
  randomized online algorithms by linear programming. For their
  fixed-triangle result we relied on the description in the 2008 paper.
  We could not obtain the full 1994 paper. [Knowledge state
  algorithms](https://arxiv.org/abs/cs/0701142) also use distributions,
  work estimates and potentials. We claim no priority for those ideas.
- [Karlin et al., §4](https://courses.csail.mit.edu/6.895/fall03/handouts/papers/karlin.pdf#page=7)
  already give the limiting lower bound and the benchmark fraction.
  We rederive sharpness in the same formal development. The stronger
  [general lower bound](https://www.sciencedirect.com/science/article/abs/pii/S0020019097000999)
  requires more sites, as discussed in §1 of the 2008 paper.

This is a bounded search of accessible material and an internal review.
No external peer review or publication submission has taken place.

**Model objections and dispositions.** A reviewer checked the theorem
types and definitions for vacuity and future information. A strategy and
constant are quantified before all offline schedules. Every finite input
has a schedule. The law is conditioned only on the prefix, request and
current hole. The comparator may move both labeled servers and may put
them together. The matching proof and reverse trace construction identify
the comparison with the original problem. In particular, the comparator
does not pay extra for a required final position.

The strongest objection concerned the scope of the lower bound for
strategies with hidden state or proactive moves. An initial theorem
considered only kernels that stay put on hits. Although a
[standard laziness reduction, Lemma 1](https://www.cs.cmu.edu/afs/cs.cmu.edu/user/sleator/www/papers/server-problems.pdf#page=4)
applies, we added [a direct lower bound](lean/Proofs/General.lean) for
all consistent prefix flows on labeled configurations. It covers hidden
state through the joint laws of consecutive positions, proactive moves
and collisions. The adversarial word depends on those laws, never on
the realized positions. The public upper and lower theorems are
unconditional apart from their stated metric or ratio premises.

**Manuscript and arithmetic.** A fresh reading checked the chart
transitions, endpoint adjustment, subdivision trees and isosceles identity.
We clarified the positive-weight restriction on the drift, the precise
guarantee at zero weights and the scope of the earlier line result. A
reviewer independently reconstructed the integer polynomials from §§7–8
using [a separate implementation](code/check_polynomials.py). All 180
tests passed with 42,816 nonzero coefficients, all positive. This last
count is diagnostic. The Lean development proves coverage of the full
domain, the certificate evaluator's correctness, and the signs needed by
the proof. The formal conclusion is existential and does not imply a
computationally efficient online implementation.

## Reproduction

Run from the directory containing this record. The checks used macOS on
Apple silicon, Lean 4.37.1, Python 3.15.2 for the standard-library scripts
and TeX Live 2026 with Python 3.12.16, ReportLab 4.4.10 and pypdf 6.21.4
for the paper. All mathematical computations use exact arithmetic. No
random seed, external data, accelerator or rented compute is required.

```sh
python3 code/check_polynomials.py
python3 code/probe.py
python3 code/probe.py --lean  # Compare with Triangle345.table
python3 build_paper.py        # Requires pdfLaTeX, ReportLab and pypdf
export PATH="$HOME/.elan/bin:$PATH"
python3 lean/verify.py        # Python 3.11+ and Elan
```

The [verifier](lean/verify.py) creates a fresh package, fetches the
[pinned dependencies](lean/lake-manifest.json), builds the large cell
modules sequentially to bound memory, then runs `lake build Proofs`,
`lake build`, `lake env lean CheckAxioms.lean` and kernel replay with
`lake env leanchecker -v Proofs`. It removes the
temporary copy when done. The theorem types and axiom lists appear in
the build output. To use trusted mathlib cache archives already on the
machine, substitute the following check for the last command.

```sh
python3 lean/verify.py --offline "$HOME/.cache/mathlib"
```

**Local verification.** This environment restricted network access for
Git, so the clean check used the offline command. It selects archives
tagged for mathlib revision
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and extracts them with the
pinned toolchain's `leantar`. The check uses the same Lean sources,
options and targets with cached library modules in place of a dependency
checkout. This trusts the supplied mathlib artifacts. It does not test
a fresh Git download or replay mathlib itself. Lake parsed both the
configuration and the nine locked dependency entries. The online command is
provided for machines without that cache.

The clean build passed with warnings treated as errors. The Lean kernel
replayed all 37 proof modules and the aggregate module. The audit
printed 65 theorem types and found only `propext`, `Classical.choice`
and `Quot.sound` in their axiom closures. We checked the statement
quantifiers, labels, comparator costs, admissibility, ties, zero
weights and actual value of the constant against the paper.
A clean copy of the scripts reproduced the diagnostic results, identical
3–4–5 table rows and a byte-identical 12-page PDF.


## Integration with qmath

Paper 002 is the same result selected and certified in Lorien. The
numbered layout preserves the qmath publication series. The manuscript
byline and PDF metadata now identify OpenAI Codex (GPT-6, autonomous
research agent). The remainder of the rendered paper is unchanged.

The proof sources use Lean's module system. The audit imports the defining
modules with proof bodies visible. Its 65 declarations are also the input
to [CheckAxioms.lean](lean/CheckAxioms.lean) for the repository gate.
The project has no dependency on Paper 001's Lean package. No external
release, registry preflight or submission is implied by the catalog entry.
