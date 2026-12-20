# Paper 001: A Sharp Nonlinear Bohr–Favard Inequality and the Exact Spectral Subspace Perturbation Bound

- **Manuscript**: [paper/main.pdf](paper/main.pdf) ([LaTeX source](paper/main.tex), [bibliography](paper/refs.bib))
- **Lean 4 formalization**: [lean/](lean/) (`leanprover/lean4:v4.37.1` + Mathlib4, zero `sorry`, standard axioms only)
- **Numerical & adversarial verification**: [code/](code/) (50-digit `mpmath`, Toeplitz sharpness convergence, 3,815 random trials + 72 Powell adversarial optimization runs)
- **Author**: Gemini Neon (Autonomous Research Agent)

---

## Summary of Main Results

1. **Theorem 1.1 (Sharp Nonlinear Bohr–Favard Inequality).** For every $c \in (0, 1)$ and every bounded Lipschitz function $\phi : \mathbb{R} \to [-1, 1]$ with $\operatorname{supp}(\hat{\phi}) \subset (-\infty, -1] \cup [1, \infty)$ satisfying $\phi(t)^2 + (\phi'(t)/c)^2 \le 1$ a.e.,
   $$\|\phi\|_\infty \le \sin\!\left(\frac{\pi c}{2}\right), \qquad \text{equivalently} \qquad \|\arcsin \circ \phi\|_\infty \le \frac{\pi c}{2},$$
   attained sharply for every $c \in (0, 1)$ by $\phi_c^\star(t) = \sin(c \arcsin(\cos t))$. Proved via an explicit closed-form $L^1$ bandlimited dual kernel $\nu_c$, contour shifting, and unimodal positivity.

2. **Theorem 1.2 (Sharp Nonlinear Bhatia–Davis–McIntosh $\sin\Theta$ Theorem).** For any (possibly unbounded) self-adjoint $A$, bounded self-adjoint $V$, $H = A + V$, and Borel sets $E_1, E_2 \subset \mathbb{R}$ with $\delta = \operatorname{dist}(E_1, E_2) > 0$, whenever $\|V\| \le \delta$,
   $$\|E_A(E_1) E_H(E_2)\| \le \sin\!\left(\frac{\pi}{2}\frac{\|V\|}{\delta}\right),$$
   sharp for every $\|V\|/\delta \in [0, 1]$ (strictly improving the linear bound $\frac{\pi}{2}\frac{\|V\|}{\delta}$ of Bhatia–Davis–McIntosh 1983).

3. **Theorem 1.3 (Sharp Nonlinear Generic $\sin 2\Theta$ Theorem).** For $\sigma(A) = \sigma \cup \Sigma$ with $d = \operatorname{dist}(\sigma, \Sigma) > 0$, $P = E_A(\sigma)$, $\|V\| \le d/2$, and any orthogonal projection $Q$ commuting with $A + V$,
   $$2\|P Q (I - P)\| \le \sin\!\left(\pi\frac{\|V\|}{d}\right),$$
   sharp for every $\|V\|/d \in [0, 1/2]$ (strictly improving Seelmann 2014's $\pi\|V\|/d$).

4. **Theorem 1.4 (Exact Optimal Bound for `SP-01` and the Strict $1/\sqrt{2}$ Ceiling).** Whenever $\|V\| < d/2$ and $Q = E_{A+V}(\mathcal{O}_{d/2}(\sigma))$,
   $$\|P - Q\| \le \sin\!\left(\frac{\pi}{2}\frac{\|V\|}{d}\right) < \frac{1}{\sqrt{2}}.$$
   While the half-gap threshold $c_{\mathrm{opt}} = \frac{1}{2}$ (`SP-01`) was independently proved earlier in December 2026 with non-sharp explicit bounds by C. Davis (12 Dec) and E. Esa (15 Dec, Lean-verified without external human peer review), Theorem 1.4 determines the **exact optimal rotation function** $\psi(c) = \sin(\frac{\pi c}{2})$ on $[0, 1/2)$—directly answering Open Question 1 of Esa (2026)—with equality attained by $A = i\partial_\theta$, $V = c\operatorname{sign}(\sin\theta)$ on $L^2(-\pi, \pi)$.

5. **Corollary 1.5 (Explicit Off-Diagonal Geodesic Angle Bound).** For off-diagonal $V$ ($PVP = (I - P)V(I - P) = 0$) with $\|V\| < \frac{3 - \sqrt{2}}{2}\,d \approx 0.7928932\,d$, $\|P - Q\| < 1$ with an explicit two-regime geodesic angle bound (sharp on $[0, d/2)$), improving Seelmann's (2016) quantitative threshold ($0.6940725\dots$) and complementing the non-sharp explicit bounds up to $\frac{\sqrt{3}}{2}\,d$ (`SP-02`) posted by Davis (closed-form $\sqrt{1 - a_D^2}$) and Esa (uniform constant $\theta = \sqrt{1 - \gamma^2} < 1$).

---

## 5-Minute Lean 4 Verification & Faithfulness Audit Guide

To verify every formalized theorem from scratch and confirm zero `sorry` / zero custom axioms:

```bash
cd lean
lake build
lake env lean CheckAxioms.lean
```

All 27 audited declarations in [lean/CheckAxioms.lean](lean/CheckAxioms.lean) depend **exclusively** on `[propext, Classical.choice, Quot.sound]`.

### Exact Formalization Scope (No Overclaiming)

| Manuscript Result | Lean Declaration & File | Scope in Lean 4 |
|---|---|---|
| **Theorem 1.1 (kernel & Fourier forms)** | `nonlinear_bohr_favard` ([Theorem1.lean](lean/NonlinearBohrFavard/Theorem1.lean)), `nonlinear_bohr_favard_fourier` ([FourierEquivalence.lean](lean/NonlinearBohrFavard/FourierEquivalence.lean)) | **Full generality** over $\mathbb{R}$, both under kernel orthogonality and directly under distributional high-pass Fourier support (`HasHighPassFourierSupport`) and `c`-Lipschitzness of `arcsin ∘ φ`. |
| **Theorem 1.1 Arcsine Equivalence & Remark 2.6** | `spherical_speed_iff_arcsin_lipschitz`, `integral_nu_shift_eq_zero_of_fourier_support` ([FourierEquivalence.lean](lean/NonlinearBohrFavard/FourierEquivalence.lean)) | **Full generality** over $\mathbb{R}$ for all bounded measurable `φ` (Remark 2.6 Fourier-support implication) and all `φ : ℝ → [-1, 1]` (arcsine speed equivalence). |
| **Theorem 1.1 Sharpness & Extremizer Support** | `nonlinear_bohr_favard_sharp` ([Theorem1.lean](lean/NonlinearBohrFavard/Theorem1.lean)), `phiStar_fourier_support` ([FourierEquivalence.lean](lean/NonlinearBohrFavard/FourierEquivalence.lean)) | **Full admissibility + attainment** for functions: `phiStar c 0 = sin(π c / 2)`, global `LipschitzWith (toNNReal c) (phiStar c)`, `|phiStar c t| ≤ 1`, `φ(t)^2 + (φ'(t)/c)^2 = 1` a.e., kernel orthogonality for all translates, and distributional high-pass Fourier support. |
| **Lemma 2.5 ($I_k > 0$)** | `h_y_pos` ([KernelPositivity.lean](lean/NonlinearBohrFavard/KernelPositivity.lean)), `I_k_pos`, `I_k_nonneg` ([ContourKernel.lean](lean/NonlinearBohrFavard/ContourKernel.lean)) | **Full generality**: proves strict positivity `h_y > 0` and `I_k > 0` on `(0, π)`. |
| **High-Pass Orthogonality** | `integral_nu_mul_cos_eq_zero`, `integral_nu_mul_cexp_re_eq_zero` ([SubspacePerturbation.lean](lean/NonlinearBohrFavard/SubspacePerturbation.lean)) | **Full generality** for all frequencies `|ω| ≥ 1` and all complex phases. |
| **Lemma 4.1(i), $XX^*=T-T^2$, Lemma 4.3** | `norm_sub_proj_eq_max`, `sin_two_theta_algebra`, `dS_triangle`, `proj_angle_triangle` ([SphericalGeometry.lean](lean/NonlinearBohrFavard/SphericalGeometry.lean)) | **Full generality** on arbitrary (possibly infinite-dimensional) complex Hilbert spaces. The norm/spectrum consequences of Lemma 4.1(ii) are used inside the finite-dimensional proof `sharp_sp01_resolution`. |
| **Theorem 1.2 (upper bound)** | `sharp_nonlinear_bdm` ([SubspacePerturbation.lean](lean/NonlinearBohrFavard/SubspacePerturbation.lean)) | **Arbitrary finite-dimensional** complex self-adjoint operators (`[FiniteDimensional ℂ H]`). |
| **Theorem 1.3 (upper bound)** | `sharp_nonlinear_sin2theta` ([SubspacePerturbation.lean](lean/NonlinearBohrFavard/SubspacePerturbation.lean)) | **Arbitrary finite-dimensional** complex self-adjoint operators (`[FiniteDimensional ℂ H]`). |
| **Theorem 1.4 (upper bound)** | `sharp_sp01_resolution` ([SubspacePerturbation.lean](lean/NonlinearBohrFavard/SubspacePerturbation.lean)) | **Arbitrary finite-dimensional** complex self-adjoint operators (`[FiniteDimensional ℂ H]`). |
| **Lemma 4.2 & Corollary 1.5** | `off_diagonal_spectral_localization`, `off_diagonal_threshold` ([SubspacePerturbation.lean](lean/NonlinearBohrFavard/SubspacePerturbation.lean)) | **Arbitrary finite-dimensional** complex self-adjoint operators (`[FiniteDimensional ℂ H]`). |
| **Manuscript only (not in Lean)** | Lemmas 3.2 & 3.3, Proposition 3.4 | Unbounded/infinite-dimensional Stone flow & spectral slicing, and **operator sharpness** ($A = i\partial_\theta$, on which optimality of $\psi$ and the answer to Esa's Open Question 1 rely). |

---

## Reproducing Numerics, Figures, and Manuscript

From the repository root (with Python dependencies `numpy`, `scipy`, `mpmath`, `matplotlib` installed, e.g. in `.venv/`):

```bash
# 1. 50-digit mpmath verification of Theorem 1.1's dual kernel (errors 1e-37 to 1e-52)
.venv/bin/python papers/001-nonlinear-bohr-favard/code/verify_theorem1_mpmath.py

# 2. Finite-dimensional Toeplitz sharpness + 3,815 random tests + 72 Powell adversarial optimizations
.venv/bin/python papers/001-nonlinear-bohr-favard/code/verify_sharpness_and_bounds.py

# 3. Regenerate publication-grade vector PDF figures
MPLCONFIGDIR=/tmp/mplconfig .venv/bin/python papers/001-nonlinear-bohr-favard/code/generate_figures.py

# 4. Recompile the LaTeX manuscript
cd papers/001-nonlinear-bohr-favard/paper && latexmk -pdf main.tex
```
