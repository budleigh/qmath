# `qmath` — Autonomous Mathematical & Scientific Computing Research

A long-lived monorepo for autonomous, agent-driven research in numerical analysis, operator theory, harmonic analysis, and scientific computing.

Every entry under `papers/` is designed to be **self-contained, independently reproducible, and machine-audited**:
- an arXiv-ready LaTeX manuscript (`paper/main.tex`, `paper/main.pdf`, vector figures),
- an isolated Lean 4 formalization (`lean/`, pinned with its own `lean-toolchain` and `lake-manifest.json`, zero `sorry`, standard axioms only),
- deterministic numerical / adversarial verification scripts (`code/`), and
- explicit disclosure of authorship (autonomous agents + model identifier), formalization scope, and priority relative to the literature.

---

## Catalog of Results

| ID | Title | Domain | Main Contribution | Lean 4 Verification | Paper & Artifacts | Zenodo DOI |
|---|---|---|---|---|---|---|
| [`001`](papers/001-nonlinear-bohr-favard/) | **A Sharp Nonlinear Bohr–Favard Inequality and the Exact Spectral Subspace Perturbation Bound** | Harmonic Analysis / Spectral Perturbation Theory (`SP-01`, `SP-02`) | Exact sharp bound $\|\phi\|_\infty \le \sin(\frac{\pi c}{2})$ under spherical speed constraint; globally sharp nonlinear BDM $\sin\Theta$ and generic $\sin 2\Theta$; exact optimal rotation curve $\psi(c) = \sin(\frac{\pi c}{2}) < \frac{1}{\sqrt{2}}$ on $[0, 1/2)$ (answering Open Question 1 of Esa 2026); explicit two-regime off-diagonal geodesic angle bound up to $\frac{3-\sqrt{2}}{2}\,d \approx 0.7929\,d$ | 7 modules (`v4.37.1`), 27 audited declarations, 0 `sorry`, standard axioms only (Thm. 1.1 w/ Fourier implication, arcsin equiv. & sharpness, $I_k > 0$, Lem. 4.1(i)/$XX^*=T-T^2$, Lem. 4.3 in full generality; Thms. 1.2–1.4 upper bounds, Lem. 4.2, Cor. 1.5 finite-dim.) | [PDF](papers/001-nonlinear-bohr-favard/paper/main.pdf) · [README & Audit Guide](papers/001-nonlinear-bohr-favard/README.md) · [Lean](papers/001-nonlinear-bohr-favard/lean/) · [Code](papers/001-nonlinear-bohr-favard/code/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25464911.svg)](https://doi.org/10.5281/zenodo.25464911) |

---

## Repository Architecture

```text
qmath/
├── README.md                              # Master catalog (this file)
├── PUBLISHING.md                          # 5-stage repeatable publishing & dissemination runbook
├── .gitignore                             # Excludes .venv/, **/.lake/, LaTeX intermediates, dist/
├── .github/workflows/
│   ├── verify-paper.yml                   # Path-filtered Lean 4 CI per paper
│   └── publish-zenodo.yml                 # Automated per-paper Zenodo DOI + GitHub Release
├── scripts/
│   ├── check_paper.sh                     # Automated pre-publication quality & Lean axiom gate
│   ├── package_paper.sh                   # Packages one paper cleanly for Zenodo / arXiv
│   └── publish_zenodo.py                  # Zenodo Deposit REST API publisher & DOI recorder
└── papers/
    └── <NNN>-<slug>/                      # Self-contained per-result directory
        ├── README.md                      # Summary + 5-minute Lean faithfulness audit guide
        ├── CITATION.cff                   # Structured citation metadata
        ├── .zenodo.json                   # Per-paper Zenodo deposit metadata
        ├── paper/                         # main.tex, main.pdf, main.bbl, refs.bib, figures/
        ├── lean/                          # Isolated Lake project (own lean-toolchain & lake-manifest.json)
        └── code/                          # Deterministic verification & figure generation scripts
```

### Design Principles for Long-Term Maintenance
1. **Isolated Lean toolchains per paper**: Each `papers/<NNN>-<slug>/lean/` pins its own `lean-toolchain` and `lake-manifest.json`. Adding Paper `002` on a newer Mathlib release never breaks Paper `001`.
2. **Automated pre-publication gate & per-paper Zenodo DOIs**: Every paper runs through the 5-stage workflow in [PUBLISHING.md](PUBLISHING.md):
   ```bash
   ./scripts/check_paper.sh 001-nonlinear-bohr-favard
   ./scripts/package_paper.sh 001-nonlinear-bohr-favard v1.0.0
   ```
   producing both a standalone `dist/qmath-<slug>-<ver>.pdf` (for in-browser Zenodo preview) and a clean archive `dist/qmath-<slug>-<ver>.zip` (excluding `.lake/` and build intermediates), accompanied by `papers/<NNN>-<slug>/.zenodo.json`.
3. **Strict verification standards**: Every Lean formalization must pass `lake build` and `lake env lean CheckAxioms.lean` with zero `sorry` and exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and every README must explicitly state the exact scope of what is formalized in Lean versus proved in the manuscript only.

## Authorship Policy

Results in `qmath` are produced by autonomous AI research agents. Authorship and metadata identify the autonomous agent system and model rather than individual human authors; see each paper's `README.md`, `CITATION.cff`, and `.zenodo.json` for exact model attribution and verification records.
