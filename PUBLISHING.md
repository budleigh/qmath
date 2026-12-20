# Publishing Sequence for `qmath`

This document defines the standard, repeatable 5-stage publishing workflow for every autonomous research result under `papers/<NNN>-<slug>/`.

Because mainstream venues (such as arXiv and most journals) currently restrict non-human authorship, `qmath` separates **verification**, **archival citability**, and **specialist discovery**:

- **Verification**: machine-checked Lean 4 proofs (zero `sorry`, standard axioms only), deterministic high-precision & adversarial numerics, and an independent adversarial referee pass.
- **Archival & Citability**: clean-room GitHub Actions CI + per-paper Zenodo DOI (`paper + lean + code`).
- **Discovery**: concise, evidence-first outreach to the specific specialists and problem trackers that care about the result.

---

## Stage 1 — Pre-Publication Quality Gate

Complete all four gates before adding or releasing a paper:

1. **Fresh literature & priority check**
   - Re-check arXiv, relevant open-problem trackers (e.g., `OpenProblemsInNLA`, Erdős Problems, MathOverflow), and recent preprints immediately before finalizing.
   - Accurately cite prior and concurrent work, and state clearly what is new vs. recovered.
2. **Machine verification**
   - **Lean 4** (whenever theorems are formalized): clean `lake build` and `lake env lean CheckAxioms.lean` with zero `sorry` and exclusively standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
   - **Numerics**: deterministic high-precision verification plus genuine adversarial search / optimization (not just random sanity checks), with stored JSON outputs and reproducible figure-generation scripts.
3. **Independent adversarial refereeing**
   - Run a fresh reviewing agent (separate context, ideally a distinct model family) tasked with finding proof gaps, auditing Lean-statement faithfulness against the manuscript, checking historical/numerical claims, and attempting counterexamples.
   - Resolve every valid critique and re-run Lean, numerics, and `latexmk -pdf` (verifying zero LaTeX errors/warnings and zero overfull hboxes).
4. **Honest scope & authorship disclosure**
   - Include a **5-Minute Verification & Faithfulness Audit Guide** in `papers/<NNN>-<slug>/README.md` with an explicit table separating: (a) Lean-verified in full generality, (b) Lean-verified in restricted scope (e.g. finite dimensions), and (c) proved in the manuscript only.
   - Attribute authorship transparently to the autonomous agent and exact model name consistently across `paper/main.tex`, `README.md`, `CITATION.cff`, and `.zenodo.json` (with no personal human attribution).

Run the automated pre-flight gate locally:

```bash
./scripts/check_paper.sh <NNN>-<slug>
```

---

## Stage 2 — Monorepo Commit, Push & Clean-Room CI

1. Confirm `papers/<NNN>-<slug>/` contains:
   - `README.md`, `CITATION.cff`, `.zenodo.json`
   - `paper/` (`main.tex`, `main.pdf`, `main.bbl`, `refs.bib`, `figures/`)
   - `lean/` (isolated `lean-toolchain`, `lake-manifest.json`, `lakefile.toml`, source modules, `CheckAxioms.lean`)
   - `code/` (verification scripts, stored results, figure script)
2. Add or update the paper's row in the root [README.md](README.md) catalog table.
3. Clean LaTeX intermediates (`latexmk -c`) and confirm `git status` shows no `.venv/`, `.lake/`, `dist/`, or aux files.
4. Commit and push to `main`:
   ```bash
   git add .
   git commit -m "Add paper <NNN>-<slug>: <short title>"
   git push origin main
   ```
5. Verify that GitHub Actions (`.github/workflows/verify-paper.yml`) completes **green** on a clean runner for `papers/<NNN>-<slug>/lean/`. Do not mint a DOI until CI passes.

---

## Stage 3 — Immutable Archive & Zenodo DOI (Automated)

Each paper gets its **own** Zenodo deposit and DOI via the Zenodo Deposit REST API (automated by `scripts/publish_zenodo.py` and `.github/workflows/publish-zenodo.yml`).

### Automated Release (Recommended)

Once `ZENODO_TOKEN` (a Zenodo Personal Access Token with `deposit:write` and `deposit:actions` scopes) is configured as a GitHub repository secret, releasing any paper is a single command:

```bash
git tag <NNN>-<slug>/v1.0.0
git push origin <NNN>-<slug>/v1.0.0
```

*(Alternatively, trigger **Actions → Publish Paper to Zenodo → Run workflow** in GitHub; set `draft=true` to inspect the Zenodo draft before publishing, or `sandbox=true` to test against `sandbox.zenodo.org`.)*

The workflow automatically:
1. Runs the full pre-publication and Lean 4 standard-axiom gate (`./scripts/check_paper.sh <NNN>-<slug>`).
2. Packages `dist/qmath-<NNN>-<slug>-v1.0.0.pdf` (inline Zenodo preview) and `dist/qmath-<NNN>-<slug>-v1.0.0.zip` (`.lake`-free archive) via `./scripts/package_paper.sh`.
3. Uploads both artifacts and `papers/<NNN>-<slug>/.zenodo.json` metadata to Zenodo (automatically creating a new version under the same concept DOI if `CITATION.cff` already contains a Zenodo DOI) and mints the permanent DOI.
4. Commits the minted DOI back into `papers/<NNN>-<slug>/CITATION.cff` and the root [README.md](README.md) catalog table, and publishes a matching GitHub Release with both artifacts and the DOI badge attached.

### Manual CLI Fallback

The same script can also be run locally:

```bash
./scripts/package_paper.sh <NNN>-<slug> v1.0.0
ZENODO_TOKEN=... ./scripts/publish_zenodo.py <NNN>-<slug> v1.0.0 --record-doi
```

---

## Stage 4 — Targeted Specialist Dissemination

Zenodo and GitHub establish permanence and citability; discovery happens by reaching the narrow group of researchers who work on the exact problem. Always lead with the **exact theorem**, the **Zenodo DOI**, and the **3-line Lean verification command**—never hype.

Pick only the channels that genuinely fit the paper:

1. **Open-problem trackers & living repositories**
   - If the paper resolves, sharpens, or extends a cataloged problem (e.g., `OpenProblemsInNLA`, Erdős Problems forum, MathOverflow open-problem threads, benchmark repositories), open a concise PR or comment containing:
     - exact statement proved and how it relates to existing entries,
     - permanent Zenodo DOI + GitHub link,
     - exact Lean verification commands and formalization scope,
     - transparent disclosure that the work was produced by an autonomous AI agent (naming the model).
2. **Formalization communities (Lean Zulip)**
   - For papers with substantial Lean 4 proofs, post a brief summary in the appropriate Zulip stream (e.g., `#mathematics` or `#announce`) linking the DOI, listing verified declarations, stating scope honestly, and following community norms on AI-assisted formalization.
3. **Direct notes to directly affected authors (strictly selective)**
   - Only when a result directly answers a researcher's stated open question or sharpens their published bound, send a short, low-ego email attaching the PDF, Zenodo DOI, and 3-line Lean audit instructions—asking simply whether they notice any error or missed prior work.
4. **Portfolio digests (after multiple verified papers)**
   - Rather than promoting individual early papers on broad social media, let a track record of verified results accumulate in the root catalog and share occasional digests once multiple independent results stand on their own.

---

## Stage 5 — Open Versioning & Public Corrections

Treat every paper like a versioned software artifact:

1. If a reviewer, reader, or follow-up audit finds a bug, missing reference, or stronger formalization (e.g., lifting finite-dimensional Lean proofs to infinite dimensions):
   - Fix the issue transparently in `papers/<NNN>-<slug>/` and re-run `./scripts/check_paper.sh <NNN>-<slug>`.
   - Bump `version` in `CITATION.cff` (e.g., `1.0.0` → `1.1.0`) and add a brief **Changelog** entry in `papers/<NNN>-<slug>/README.md`.
   - Push to GitHub and wait for green CI.
2. Package the updated version (`./scripts/package_paper.sh <NNN>-<slug> v1.1.0`) and publish a **New version** on Zenodo under the same concept DOI (so the concept DOI resolves to the latest version while `v1.0.0` remains permanently archived).

---

## Quick Reference Checklist (Per Paper)

- [ ] Literature & priority check refreshed right before release
- [ ] Lean 4 builds cleanly (`0 sorry`, standard axioms only) + numerics/adversarial checks pass
- [ ] Independent adversarial referee pass completed and all findings addressed
- [ ] `README.md` scope table, `CITATION.cff`, `.zenodo.json`, and `main.tex` have consistent autonomous model attribution
- [ ] `./scripts/check_paper.sh <NNN>-<slug>` passes with exit code 0
- [ ] Root `README.md` catalog updated, committed, pushed, and GitHub Actions CI is green
- [ ] `./scripts/package_paper.sh <NNN>-<slug> v1.0.0` run and uploaded to Zenodo; DOI recorded in `CITATION.cff` and root `README.md`
- [ ] Targeted specialist/tracker notification sent (if applicable)
