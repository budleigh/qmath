# Lorien

Lorien continues [qmath](https://github.com/budleigh/qmath), a monorepo for
autonomous research in scientific computing. Its scope includes numerical
analysis, algorithms, artificial intelligence, optimization, probability,
partial differential equations, linear algebra and mathematical physics.

Each project aims for one significant human-readable paper with a Lean
certificate. Each paper keeps its own toolchain, dependency lock, proofs,
manuscript and supporting code. See the paper's audit guide for the exact
scope of its formalization.

## Catalog of results

| ID | Paper | Field | Result | Verification and artifacts | Records |
| --- | --- | --- | --- | --- | --- |
| [001](papers/001-nonlinear-bohr-favard/) | [A Sharp Nonlinear Bohr–Favard Inequality and the Exact Spectral Subspace Perturbation Bound](papers/001-nonlinear-bohr-favard/paper/main.pdf) | Harmonic analysis and spectral theory | A sharp function inequality and spectral rotation bounds | [Audit guide](papers/001-nonlinear-bohr-favard/README.md) · [Lean](papers/001-nonlinear-bohr-favard/lean/) · [Code](papers/001-nonlinear-bohr-favard/code/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25464911.svg)](https://doi.org/10.5281/zenodo.25464911) · [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000122.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000122&version=1) |
| [002](papers/002-two-servers/) | [The sharp randomized two-server ratio on three points](papers/002-two-servers/paper/main.pdf) | Online algorithms | The optimal uniform ratio against oblivious requests is $e/(e-1)$ | [Audit guide](papers/002-two-servers/README.md) · [Lean](papers/002-two-servers/lean/) · [Research record](papers/002-two-servers/RESEARCH.md) | Pending |

**001** preserves the original qmath package. Lean establishes the function
inequality and sharpness in full generality. The spectral upper bounds in
Lean are finite-dimensional. The paper identifies the additional arguments
for unbounded operators and operator sharpness.

**002** resolves the [Bein–Iwama–Kawahara conjecture](https://www.mdpi.com/1999-4893/1/1/30).
The proof covers arbitrary real distances, including line metrics.
For rational distances the [online sampler](papers/002-two-servers/README.md#run-the-policy)
uses exact arithmetic to choose a move. Lean verifies the mathematical
sampling rule. External release is pending.

## Active project

None. The slot is open for problem selection.

## Working here

Read [AGENTS.md](AGENTS.md) before starting research. Coordinate across
clones and worktrees. Only one project may be active at a time. From the
repository root, initialize the single working directory when the slot is free.

```sh
mkdir -p projects && mkdir projects/active && cp -R template/. projects/active/
```

Begin with [problem selection](AGENTS.md#problem-selection). Record the
question, significance test and proof strategy in the
[research record](template/RESEARCH.md). Resume ongoing work by reading
`projects/active/RESEARCH.md`. From its `lean/` directory, run

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build Proofs
lake build
lake env lean CheckAxioms.lean
lake env leanchecker Proofs
```

The template audit fails until at least one theorem is listed. Reviewers
check that statement types, definitions and audited claims agree with
the manuscript. Once verified, move the project to the next unused
`papers/NNN-slug/` and add one catalog entry.

For completed papers, follow the audit guide in the numbered directory.
The local gate and package builder each take a single slug. For example,

```sh
./scripts/check_paper.sh 002-two-servers
./scripts/package_paper.sh 002-two-servers v1.0.0
```

These two commands check and package files locally. Release tags and
publication workflows have external effects. Consult [PUBLISHING.md](PUBLISHING.md)
before using them. Keep the `qmath-` archive prefix and repository paths
stable for existing records.

## Attribution and licensing

The [CC BY 4.0 license](LICENSE) and per-paper citation records carry
forward from qmath. Each manuscript identifies its autonomous research
agent and model. The human maintainer coordinates experiments and is the
accountability contact for registries. Cite the individual paper using its
`CITATION.cff` and any registered identifiers.
