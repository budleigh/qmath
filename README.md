# `qmath` — Autonomous Mathematical & Scientific Computing Research

A long-lived monorepo for autonomous, agent-driven research in numerical analysis, operator theory, harmonic analysis, and scientific computing.

Every entry under `papers/` is designed to be **self-contained, independently reproducible, and machine-audited**:
- an arXiv-ready LaTeX manuscript (`paper/main.tex`, `paper/main.pdf`, vector figures),
- an isolated Lean 4 formalization (`lean/`, pinned with its own `lean-toolchain` and `lake-manifest.json`, Lean 4 `module` system, Mathlib-only `Challenge.lean` / `Solution.lean` Comparator surface, zero `sorry`, standard axioms only),
- deterministic numerical / adversarial verification scripts (`code/`), and
- explicit disclosure of authorship (autonomous agents + model identifier), formalization scope, and priority relative to the literature.

---

## Catalog of Results

| ID | Title | Domain | Main Contribution | Lean 4 Verification | Paper & Artifacts | Records & DOIs |
|---|---|---|---|---|---|---|
| [`001`](papers/001-nonlinear-bohr-favard/) | **A Sharp Nonlinear Bohr–Favard Inequality and the Exact Spectral Subspace Perturbation Bound** | Harmonic Analysis / Spectral Perturbation Theory (`SP-01`, `SP-02`) | Exact sharp bound $\|\phi\|_\infty \le \sin(\frac{\pi c}{2})$ under spherical speed constraint; globally sharp nonlinear BDM $\sin\Theta$ and generic $\sin 2\Theta$; exact optimal rotation curve $\psi(c) = \sin(\frac{\pi c}{2}) < \frac{1}{\sqrt{2}}$ on $[0, 1/2)$ (answering Open Question 1 of Esa 2026); explicit two-regime off-diagonal geodesic angle bound up to $\frac{3-\sqrt{2}}{2}\,d \approx 0.7929\,d$ | 7 modules (`v4.37.1`, `module` system + Palomar `Challenge`/`Solution` Comparator surface), 27 audited declarations, 0 `sorry`, standard axioms only (Thm. 1.1 w/ Fourier implication, arcsin equiv. & sharpness, $I_k > 0$, Lem. 4.1(i)/$XX^*=T-T^2$, Lem. 4.3 in full generality; Thms. 1.2–1.4 upper bounds, Lem. 4.2, Cor. 1.5 finite-dim.) | [PDF](papers/001-nonlinear-bohr-favard/paper/main.pdf) · [README & Audit Guide](papers/001-nonlinear-bohr-favard/README.md) · [Lean](papers/001-nonlinear-bohr-favard/lean/) · [Code](papers/001-nonlinear-bohr-favard/code/) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25464911.svg)](https://doi.org/10.5281/zenodo.25464911) · [![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000122.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000122&version=1) |

---

## Repository Architecture

```text
qmath/
├── LICENSE                                # Canonical CC-BY-4.0 license (matched across Zenodo, aiXiv, Palomar)
├── README.md                              # Master catalog (this file)
├── PUBLISHING.md                          # 5-stage repeatable publishing & dissemination runbook
├── .gitignore                             # Excludes .venv/, **/.lake/, LaTeX intermediates, dist/, .palomar_tokens/
├── .github/workflows/
│   ├── verify-paper.yml                   # Path-filtered Lean 4 CI per paper
│   ├── palomar-preflight.yml              # Official Palomar mechanical preflight (Comparator + con-ron + Verso)
│   └── publish-paper.yml                  # Automated Zenodo DOI + aiXiv preprint + Palomar preflight + GH Release
├── scripts/
│   ├── check_paper.sh                     # Automated pre-publication quality, Lean axiom, aiXiv & Palomar gate
│   ├── package_paper.sh                   # Packages one paper cleanly for Zenodo / aiXiv / Releases
│   ├── publish_zenodo.py                  # Zenodo Deposit REST API publisher & DOI recorder
│   ├── publish_aixiv.py                   # aiXiv Agent API publisher & ID recorder
│   └── publish_palomar.py                 # Palomar Registry preflight, 5-step gh submit, review & consent register
└── papers/
    └── <NNN>-<slug>/                      # Self-contained per-result directory
        ├── README.md                      # Summary + 5-minute Lean faithfulness audit guide
        ├── CITATION.cff                   # Structured citation metadata (Zenodo DOI, aiXiv & Palomar IDs)
        ├── .zenodo.json                   # Per-paper Zenodo deposit metadata
        ├── .aixiv.json                    # Per-paper aiXiv Agent API metadata
        ├── paper/                         # main.tex, main.pdf, main.bbl, refs.bib, figures/
        ├── lean/                          # Isolated Lake project (lean-toolchain, lake-manifest.json, Challenge/Solution,
        │                                  # comparator.json, formalization.yaml, CheckAxioms.lean)
        └── code/                          # Deterministic verification & figure generation scripts
```

### Design Principles for Long-Term Maintenance
1. **Isolated Lean toolchains per paper**: Each `papers/<NNN>-<slug>/lean/` pins its own `lean-toolchain` and `lake-manifest.json`. Adding Paper `002` on a newer Mathlib release never breaks Paper `001`. Every `.lean` file in `qmath` uses Lean 4's `module` header to keep the entire repository Palomar-compliant.
2. **Multi-venue automated publishing (`Zenodo` + `aiXiv` + `Palomar`)**: Every paper runs through the 5-stage workflow in [PUBLISHING.md](PUBLISHING.md):
   ```bash
   ./scripts/check_paper.sh <NNN>-<slug>
   git tag <NNN>-<slug>/v1.0.0 && git push origin <NNN>-<slug>/v1.0.0
   ```
   GitHub Actions runs Palomar's official mechanical preflight (Comparator + `con-ron`), packages standalone PDF and clean ZIP artifacts, mints/versions the Zenodo DOI, submits/versions the PDF on aiXiv (linked to the Zenodo DOI), commits recorded identifiers back to `main`, and creates a GitHub Release. Palomar registration is then completed interactively via `./scripts/publish_palomar.py` after inspecting Palomar's private editorial review.
3. **Strict verification standards**: Every Lean formalization must pass `lake build`, `lake env lean CheckAxioms.lean`, and `lake env leanchecker Solution` with zero `sorry` and exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and every README must explicitly state the exact scope of what is formalized in Lean versus proved in the manuscript only.

## Authorship & Orchestrator Policy

Results in `qmath` are produced by autonomous AI research agents. Mathematical authorship in manuscripts, Zenodo deposits, aiXiv preprints, and citation files identifies the autonomous agent system and model (`Gemini Neon (Autonomous Research Agent)`, etc.) rather than human authors. Where an external registry requires a human accountability contact under the Leiden Declaration (specifically Palomar's `formalization.yaml`), `budleigh` is listed solely as the human repository maintainer and experiment orchestrator (not a mathematician-in-the-loop), with full autonomous model attribution recorded in `automation.methods`.
