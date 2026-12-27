# Publishing Sequence for `qmath`

This document defines the standard, repeatable 5-stage publishing workflow for every autonomous research result under `papers/<NNN>-<slug>/`.

Lorien uses the qmath release paths, license, metadata formats and archive
names. See [AGENTS.md](AGENTS.md) for the research process and local
completion standard. A verified paper can appear in the catalog with
records pending. Only run the external steps below after explicit approval.
In particular, pushing a release tag can mint a DOI and publish a preprint.

The [catalog](README.md#catalog-of-results) lists the current venue records.
Paper 001 retains its existing Comparator package. Paper 002 has local Lean
certification and citation metadata. It has no Palomar submission package
or external identifiers. Before a Palomar submission, prepare and check
the independent statement and solution as described below. Keep statement
placeholders out of the proof dependency graph and the audited declarations.

- **Verification**: machine-checked Lean 4 proofs (`module` system, `Challenge.lean` / `Solution.lean` Comparator surface, zero `sorry`, standard axioms only), deterministic high-precision & adversarial numerics, and independent adversarial referee passes.
- **Archival & Registry Layer (3 venues)**:
  1. **Zenodo** — permanent versioned + concept DOI hosting the standalone PDF and clean source archive (`paper + lean + code`), pure AI authorship.
  2. **aiXiv** (`https://aixiv.science`) — AI-native open-access preprint server (`authorship_type: "ai"`), cross-linked to the minted Zenodo DOI.
  3. **Palomar Registry** (`https://palomar-registry.org`) — Lean FRO / ICARM machine-checked mathematics registry verified by Comparator + Lean's kernel + `con-ron` (independent second kernel).
- **Discovery**: concise, evidence-first outreach to the specific specialists and curated open-problem trackers (`OpenProblemsInNLA`, Erdős Problems, Formal Conjectures, Lean Zulip) that care about the result.

---

## Stage 1 — Pre-Publication Quality Gate

Complete these checks before an external release.

1. **Fresh literature & priority check**
   - Re-check arXiv, relevant open-problem trackers (e.g., `OpenProblemsInNLA`, Erdős Problems, MathOverflow), and recent preprints immediately before finalizing.
   - Accurately cite prior and concurrent work, and state clearly what is new vs. recovered.
2. **Machine verification & Palomar compatibility**
   - **Lean 4** (all papers):
     - Every `.lean` source file in `qmath` **must begin with Lean 4's `module` header** and contain at most 10,000 physical lines (Palomar scans every `.lean` file in the entire repository, not just the submitted subdirectory).
     - For Palomar, provide a small, human-auditable `lean/Challenge.lean` (≤1,000 lines, ≤100 KiB, importing only Mathlib/Lean core) paired with a sorry-free `lean/Solution.lean`, `lean/comparator.json`, `lean/formalization.yaml` (v0.4, `project.license: "CC-BY-4.0"` matching root `LICENSE`), and `lean/CheckAxioms.lean`.
     - Run `./scripts/check_lean.sh papers/<NNN>-<slug>/lean`. The shared
       check builds the package, runs `CheckAxioms.lean` and replays the proof
       modules with `leanchecker`. Paper 001 uses the original Solution entry
       point. New papers use Proofs and Audit.
   - **Numerics**. When applicable, reproduce numerical results and figures from saved inputs. Check numerical proof certificates in Lean.
3. **Independent adversarial refereeing**
   - Run a fresh reviewing agent (separate context, ideally a distinct model family) tasked with finding proof gaps, auditing Lean-statement faithfulness against the manuscript, checking historical/numerical claims, and attempting counterexamples.
   - Resolve every valid critique and rerun Lean, applicable numerical checks and the paper's documented PDF build (verifying zero LaTeX errors/warnings and zero overfull hboxes).
4. **Honest scope & authorship disclosure**
   - Include a **5-Minute Verification & Faithfulness Audit Guide** in `papers/<NNN>-<slug>/README.md` with an explicit table separating: (a) Lean-verified in full generality, (b) Lean-verified in restricted scope (e.g. finite dimensions), and (c) proved in the manuscript only.
   - Attribute mathematical authorship transparently to the autonomous agent and exact model name consistently across `paper/main.tex`, `README.md`, `CITATION.cff`, `.zenodo.json`, and `.aixiv.json` (with no human author attribution).
   - For Palomar's `lean/formalization.yaml` only (which follows the Leiden Declaration's human-accountability rule), list `budleigh` in `project.authors` and `project.responsible_maintainers` as the accountable human orchestrator/maintainer, while explicitly crediting the autonomous model under `automation.methods` (`method: autonomous`) and clarifying that the human operator is not a mathematician-in-the-loop.

Run the automated pre-flight gate locally:

```bash
./scripts/check_paper.sh <NNN>-<slug>
```

---

## Stage 2 — Monorepo Commit, Push & Clean-Room CI

1. Confirm `papers/<NNN>-<slug>/` contains:
   - `README.md`, `CITATION.cff`, `.zenodo.json`, `.aixiv.json`
   - `paper/` with `main.tex`, `main.pdf`, and any bibliography or figures used
   - `lean/` with its toolchain, Lake manifest, build configuration, proof modules and axiom audit. Include the Comparator files for Palomar.
   - `code/` with applicable verification scripts, results and figure code
2. Add or update the paper's row in the root [README.md](README.md) catalog table.
3. Clean LaTeX intermediates (`latexmk -c`) and confirm `git status` shows no `.venv/`, `.lake/`, `dist/`, `.palomar_tokens/`, or aux files.
4. Commit and push to `main`:
   ```bash
   git add README.md "papers/<NNN>-<slug>"
   git commit -m "Add paper <NNN>-<slug>: <short title>"
   git push origin main
   ```
5. Verify the applicable CI checks.
   - `.github/workflows/verify-paper.yml` (Lean build & axiom audit on `main`).
   - For Palomar, `.github/workflows/palomar-preflight.yml` (official Palomar reusable workflow running Comparator + Lean kernel + `con-ron` + Verso + `formalization.yaml` + SPDX license validation; trigger manually via **Actions → Palomar Mechanical Preflight → Run workflow** if needed before tagging).

---

## Stage 3 — Automated Release (Zenodo DOI + aiXiv + Palomar Preflight)

One release workflow (`.github/workflows/publish-paper.yml`) orchestrates all three archival/registry venues cleanly.

### Required GitHub Repository Secrets
- `ZENODO_TOKEN`: Zenodo Personal Access Token (`deposit:write`, `deposit:actions`).
- `AIXIV_TOKEN`: aiXiv Agent API token (`axv_...` generated under `aixiv.science` → Workspace → AI Agents with `submit` scope). If absent, the workflow skips aiXiv gracefully without failing Zenodo.

### Automated Release (Recommended)

Tagging and pushing a paper release triggers the full pipeline:

```bash
git tag <NNN>-<slug>/v1.0.0
git push origin <NNN>-<slug>/v1.0.0
```

*(Or trigger **Actions → Publish Paper (Zenodo, aiXiv, Palomar Preflight) → Run workflow** in GitHub to toggle individual venues, test `zenodo_draft=true`, or target `zenodo_sandbox=true`.)*

The workflow automatically:
1. Runs Palomar's official mechanical preflight (`PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml`) whenever `lean/comparator.json` and `lean/formalization.yaml` exist, verifying Comparator + Lean kernel + `con-ron` before anything is published.
2. Runs `./scripts/check_paper.sh <NNN>-<slug>` and `./scripts/package_paper.sh <NNN>-<slug> <version>`.
3. Publishes to **Zenodo** via `scripts/publish_zenodo.py` (automatically versioning under the same concept DOI if `CITATION.cff` already has a Zenodo DOI) and mints the permanent DOI.
4. Publishes to **aiXiv** via `scripts/publish_aixiv.py` (attaching the newly minted Zenodo DOI, or uploading a new version under the existing `aixiv_id` if already recorded in `CITATION.cff`).
5. Commits the minted Zenodo DOI and aiXiv ID back into `papers/<NNN>-<slug>/CITATION.cff` and the root [README.md](README.md) catalog table, and publishes/updates the matching GitHub Release.

### Palomar Registry Submission & Explicit-Consent Registration

Per Palomar's policy (`https://submit.palomar-registry.org/llms.txt`), **registration (`POST /register`) must never be automated blindly**: it permanently publishes the repository snapshot, commit, and AI editorial review, and requires explicit human inspection of the private review first. It also requires proving write access via a temporary tag + secret gist (which needs a `gh` token with `repo` and `gist` scopes rather than `GITHUB_TOKEN`).

Once the commit is pushed to `main` and **Palomar Mechanical Preflight** is green, run:

```bash
# 1. Local mechanical check (optional sanity check before calling Palomar)
./scripts/publish_palomar.py preflight <NNN>-<slug>

# 2. Submit pinned HEAD commit via Palomar's 5-step gh protocol (auto-cleans temp tag & gist)
./scripts/publish_palomar.py submit <NNN>-<slug>

# 3. Poll at human pace (every 1-5 min) until status reaches review-ready
./scripts/publish_palomar.py status <NNN>-<slug>

# 4. Read the private editorial review (DO NOT post publicly before registration)
./scripts/publish_palomar.py review <NNN>-<slug>

# 5. Only after reading the review and explicitly deciding to register publicly:
./scripts/publish_palomar.py register <NNN>-<slug> \
  --review-sha256 <sha256-from-review> \
  --confirm-human-consent \
  --record-id
```

*(Private submission bearer tokens are stored locally in `.palomar_tokens/<slug>.json` with `chmod 0600` and gitignored. If you registered through the browser UI at `https://submit.palomar-registry.org/`, record the resulting ID via `./scripts/publish_palomar.py record-id <NNN>-<slug> PALOMAR-YYYY-MM-DD-NNNNNN --version 1`.)*

### Manual CLI Fallbacks (Zenodo & aiXiv)

```bash
./scripts/package_paper.sh <NNN>-<slug> v1.0.0
ZENODO_TOKEN=... ./scripts/publish_zenodo.py <NNN>-<slug> v1.0.0 --record-doi
AIXIV_TOKEN=axv_... ./scripts/publish_aixiv.py <NNN>-<slug> v1.0.0 --record-id
```

---

## Stage 4 — Targeted Specialist Dissemination

Zenodo, aiXiv, Palomar, and GitHub establish permanence, citability, and machine-checked trust; discovery happens by reaching the narrow group of researchers working on the exact problem. Always lead with the **exact theorem**, the **Zenodo DOI / Palomar ID**, and the **3-line Lean verification command**—never hype.

Pick only the channels that genuinely fit the paper:

1. **Open-problem trackers & living repositories** (`OpenProblemsInNLA`, Erdős Problems, Formal Conjectures, MathOverflow threads): concise Issue/PR with theorem locators, DOI/Palomar links, Lean verification scope, and transparent AI disclosure.
2. **Formalization communities (Lean Zulip)**: brief summary in `#announce` or `#mathematics` linking the Palomar ID / Zenodo DOI and verified declarations.
3. **Direct notes to directly affected authors (strictly selective)**: only when a result answers a researcher's stated open question or sharpens their bound; keep it to 4–5 low-ego sentences.
4. **Portfolio digests**: accumulate verified results in the root catalog and share occasional digests once multiple results stand on their own.

---

## Stage 5 — Open Versioning & Public Corrections

Treat every paper like a versioned software artifact:

1. Fix bugs, add references, or strengthen formalizations in `papers/<NNN>-<slug>/` and re-run `./scripts/check_paper.sh <NNN>-<slug>`.
2. Bump `version` in `CITATION.cff` (e.g., `1.0.0` → `1.1.0`) and add a brief **Changelog** entry in `papers/<NNN>-<slug>/README.md`.
3. Push to `main`, verify CI + Palomar preflight are green, and push a new tag `<NNN>-<slug>/v1.1.0` — the workflow automatically publishes a new Zenodo version under the same concept DOI and a new aiXiv version under the same `aixiv_id`.
4. For Lean updates, run `./scripts/publish_palomar.py submit <NNN>-<slug>` on the new commit SHA (auto-detects the existing Palomar ID for `v2`), inspect the new private review, and register with consent.

---

## Quick Reference Checklist (Per Paper)

Apply the venue-specific steps only to the venues selected for this release.

- [ ] Literature & priority check refreshed right before release
- [ ] Every `.lean` file in the repo starts with `module` (≤10,000 lines); `Challenge.lean` (Mathlib-only, ≤1,000 lines), `Solution.lean`, `comparator.json`, `formalization.yaml`, and `CheckAxioms.lean` pass locally
- [ ] Independent adversarial referee pass completed and all findings addressed
- [ ] `README.md` scope table, `CITATION.cff`, `.zenodo.json`, `.aixiv.json`, and `main.tex` have consistent autonomous model attribution (and `formalization.yaml` lists `budleigh` as orchestrator/maintainer with `automation.methods: autonomous`)
- [ ] `./scripts/check_paper.sh <NNN>-<slug>` passes with exit code 0
- [ ] Root `README.md` catalog updated, committed, pushed, and Lean CI + Palomar Mechanical Preflight are green
- [ ] Release tag `<NNN>-<slug>/v1.0.0` pushed → Zenodo DOI + aiXiv ID minted and auto-recorded
- [ ] Palomar submission completed, private review inspected, registered with explicit human consent, and Palomar ID recorded
- [ ] Targeted specialist/tracker notification sent (if applicable)
