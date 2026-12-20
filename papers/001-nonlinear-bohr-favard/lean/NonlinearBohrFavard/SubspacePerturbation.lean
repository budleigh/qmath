module

public import NonlinearBohrFavard.Theorem1
public import NonlinearBohrFavard.SphericalGeometry
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Sharp Nonlinear Subspace Perturbation Theorems (Theorems 2, 3, 4 and Corollary 5)

This module deduces our four main operator-theoretic theorems from Theorem 1
(`NonlinearBohrFavard.Theorem1`) and Hilbert-space spherical geometry
(`NonlinearBohrFavard.SphericalGeometry`), for any self-adjoint operators on
any finite-dimensional complex Hilbert space `H`:

* **High-pass orthogonality** (`integral_nu_mul_cos_eq_zero`, `integral_nu_mul_sin_eq_zero`,
  `integral_nu_mul_cexp_re_eq_zero`): for every `|ω| ≥ 1`, the dual kernel `nu c` is
  orthogonal to `cos(ω t)` and `sin(ω t)`.
* **Theorem 2 (`sharp_nonlinear_bdm`)**: Sharp Nonlinear Bhatia–Davis–McIntosh `sin Θ`
  theorem: for self-adjoint `A, H` with `dist(E₁, E₂) ≥ δ > 0` and `‖H - A‖ ≤ δ`,
  `‖E_A(E₁) * E_H(E₂)‖ ≤ sin(π / 2 * (‖H - A‖ / δ))`.
* **Theorem 3 (`sharp_nonlinear_sin2theta`)**: Sharp Nonlinear Generic `sin 2Θ` theorem:
  for self-adjoint `A, V`, `P = E_A(σ)` with `dist(σ, Σ) ≥ d > 0`, `‖V‖ ≤ d / 2`, and
  ANY orthogonal projection `Q` commuting with `A + V`,
  `2 * ‖P * Q * (1 - P)‖ ≤ sin(π * (‖V‖ / d))`.
* **Theorem 4 (`sharp_sp01_resolution`)**: Sharp resolution of `SP-01` with the
  strict `1 / √2` ceiling: whenever `‖V‖ < d / 2` and `Q = E_{A+V}(O_{d/2}(σ))`,
  `‖P - Q‖ ≤ sin(π / 2 * (‖V‖ / d)) < 1 / √2`.
* **Corollary 5 (`off_diagonal_threshold`)**: Off-diagonal threshold improvement on `SP-02`:
  if `P V P = 0`, `(1 - P) V (1 - P) = 0`, and `‖V‖ < (3 - √2) / 2 * d`, then `‖P - Q‖ < 1`,
  with the explicit two-regime geodesic angle bound.
-/

noncomputable section

open Real Complex MeasureTheory Filter Topology Set InnerProductSpace
open scoped Real InnerProductSpace Classical

namespace NonlinearBohrFavard

/-! ### Section 1: High-pass orthogonality of the dual kernel `nu c` -/

/-- By evenness of `nu c` and oddness of `sin`, `∫ nu c t * sin(ω t) dt = 0` for all `ω : ℝ`. -/
lemma integral_nu_mul_sin_eq_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ω : ℝ) :
    ∫ t : ℝ, nu c t * Real.sin (ω * t) = 0 := by
  have hint : Integrable (fun t : ℝ => nu c t * Real.sin (ω * t)) volume := by
    refine (integrable_nu hc0 hc1).norm.mono'
      ((continuous_nu hc0 hc1).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |nu c t| * |Real.sin (ω * t)| ≤ |nu c t| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |nu c t| := mul_one _
  have htend : Tendsto (fun R : ℝ => ∫ t in (-R)..R, nu c t * Real.sin (ω * t))
      atTop (𝓝 (∫ t : ℝ, nu c t * Real.sin (ω * t))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hzero : ∀ R : ℝ, ∫ t in (-R)..R, nu c t * Real.sin (ω * t) = 0 := by
    intro R
    have hcomp := intervalIntegral.integral_comp_neg (f := fun t => nu c t * Real.sin (ω * t))
      (a := -R) (b := R)
    simp only [neg_neg] at hcomp
    have hneg : ∀ t : ℝ, nu c (-t) * Real.sin (ω * (-t)) = -(nu c t * Real.sin (ω * t)) := fun t => by
      rw [nu_even, mul_neg, Real.sin_neg, mul_neg]
    simp_rw [hneg] at hcomp
    rw [intervalIntegral.integral_neg] at hcomp
    linarith
  simp_rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- For `1 < ω`, `∫ nu c t * cos(ω t) dt = 0` via Fubini and one integration by parts on `[-1, 1]`. -/
lemma integral_nu_mul_cos_eq_zero_of_gt_one {c ω : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hω : 1 < ω) :
    ∫ t : ℝ, nu c t * Real.cos (ω * t) = 0 := by
  have hint : Integrable (fun t : ℝ => nu c t * Real.cos (ω * t)) volume := by
    refine (integrable_nu hc0 hc1).norm.mono'
      ((continuous_nu hc0 hc1).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |nu c t| * |Real.cos (ω * t)| ≤ |nu c t| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |nu c t| := mul_one _
  have htend_full : Tendsto (fun R : ℝ => ∫ t in (-R)..R, nu c t * Real.cos (ω * t))
      atTop (𝓝 (∫ t : ℝ, nu c t * Real.cos (ω * t))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  -- Define smooth function g(x) = F c x / (ω + x) on [-1, 1] (no pole since ω > 1)
  let g : ℂ → ℂ := fun z => F c z / ((ω : ℂ) + z)
  have hopen : IsOpen {z : ℂ | chiHat c z ≠ 0 ∧ (ω : ℂ) + z ≠ 0} :=
    (isOpen_ne.preimage (differentiable_chiHat c).continuous).inter
      (isOpen_ne.preimage (continuous_const.add continuous_id))
  have hmem_Icc : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ {z : ℂ | chiHat c z ≠ 0 ∧ (ω : ℂ) + z ≠ 0} := by
    intro x hx
    refine ⟨chiHat_ne_zero_half_strip hc0 hc1 (by simp [hx.1]) (by simp [hx.2]) (by simp), ?_⟩
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
  have hdiff_on : DifferentiableOn ℂ g {z : ℂ | chiHat c z ≠ 0 ∧ (ω : ℂ) + z ≠ 0} := by
    intro z hz
    have hF_diff : DifferentiableAt ℂ (F c) z := by
      unfold F
      have hnum : DifferentiableAt ℂ (fun w => (π : ℂ) * (Real.cos (π * c / 2) : ℂ) *
          Complex.cos ((π : ℂ) * w / 2)) z :=
        (Complex.differentiableAt_cos.comp z ((differentiableAt_id.const_mul (π : ℂ)).div_const 2)).const_mul _
      exact hnum.div (differentiable_chiHat c z) hz.1
    exact (hF_diff.div (differentiableAt_id.const_add (ω : ℂ)) hz.2).differentiableWithinAt
  have hg_diff : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (x : ℂ)) x :=
    fun x hx => (hdiff_on.differentiableAt (hopen.mem_nhds (hmem_Icc x hx))).hasDerivAt.comp_ofReal
  have hg_cont : ContinuousOn (fun x : ℝ => g (x : ℂ)) (Icc (-1) 1) :=
    fun x hx => (hg_diff x hx).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn (fun x : ℝ => deriv g (x : ℂ)) (Icc (-1) 1) := fun x hx =>
    (((hdiff_on.deriv hopen).continuousOn.continuousAt (hopen.mem_nhds (hmem_Icc x hx))).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0 ⟨by norm_num, by norm_num⟩)
  have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0 ⟨by norm_num, by norm_num⟩)
  -- For every R > 0, express ∫_{-R}^R nu(t) cos(ω t) dt via Fubini and split sin(R(ω + x))
  have hR_bound : ∀ R : ℝ, 0 < R →
      |∫ t in (-R)..R, nu c t * Real.cos (ω * t)| ≤ (4 * (M₀ + M₁) / π) / R := by
    intro R hR
    have hleR : -R ≤ R := by linarith
    -- Complexify: ∫_{-R}^R nu(t) cos(ω t) dt = ∫_{-R}^R nu(t) exp(i ω t) dt (since sin part is odd)
    have hsin_zero : ∫ t in (-R)..R, nu c t * Real.sin (ω * t) = 0 := by
      have hcomp := intervalIntegral.integral_comp_neg (f := fun t => nu c t * Real.sin (ω * t))
        (a := -R) (b := R)
      simp only [neg_neg] at hcomp
      have hneg : ∀ t : ℝ, nu c (-t) * Real.sin (ω * (-t)) = -(nu c t * Real.sin (ω * t)) := fun t => by
        rw [nu_even, mul_neg, Real.sin_neg, mul_neg]
      simp_rw [hneg] at hcomp
      rw [intervalIntegral.integral_neg] at hcomp
      linarith
    have hcomplex_eq : ((∫ t in (-R)..R, nu c t * Real.cos (ω * t) : ℝ) : ℂ) =
        ∫ t in (-R)..R, (nu c t : ℂ) * Complex.exp (I * (ω : ℂ) * (t : ℂ)) := by
      rw [← intervalIntegral.integral_ofReal]
      have hsplit : ∀ t : ℝ, (nu c t : ℂ) * Complex.exp (I * (ω : ℂ) * (t : ℂ)) =
          ((nu c t * Real.cos (ω * t) : ℝ) : ℂ) + I * ((nu c t * Real.sin (ω * t) : ℝ) : ℂ) := by
        intro t
        have hexp : Complex.exp (I * (ω : ℂ) * (t : ℂ)) =
            (Real.cos (ω * t) : ℂ) + I * (Real.sin (ω * t) : ℂ) := by
          have harg : I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I := by push_cast; ring
          rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
        rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul]; ring
      simp_rw [hsplit]
      have hi1 : IntervalIntegrable (fun t : ℝ => ((nu c t * Real.cos (ω * t) : ℝ) : ℂ)) volume (-R) R :=
        (Complex.continuous_ofReal.comp ((continuous_nu hc0 hc1).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ => I * ((nu c t * Real.sin (ω * t) : ℝ) : ℂ)) volume (-R) R :=
        (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_nu hc0 hc1).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_zero,
        Complex.ofReal_zero, mul_zero, add_zero]
    -- Apply Fubini using nu_eq_complex_integral
    let H : ℝ → ℝ → ℂ := fun t x => F c (x : ℂ) * Complex.exp (I * ((ω : ℂ) + (x : ℂ)) * (t : ℂ))
    have hH_cont : ContinuousOn (Function.uncurry H) (Icc (-R) R ×ˢ Icc (-1) 1) := by
      have hF : ContinuousOn (fun p : ℝ × ℝ => F c (p.2 : ℂ)) (Icc (-R) R ×ˢ Icc (-1) 1) :=
        (continuousOn_F_half_strip hc0 hc1).comp
          (Complex.continuous_ofReal.comp continuous_snd).continuousOn
          fun p hp => ⟨hp.2.1, hp.2.2, le_rfl⟩
      have he : Continuous (fun p : ℝ × ℝ => Complex.exp (I * ((ω : ℂ) + (p.2 : ℂ)) * (p.1 : ℂ))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.comp continuous_snd))).mul
            (Complex.continuous_ofReal.comp continuous_fst))
      exact hF.mul he.continuousOn
    have hstep1 : ∫ t in (-R)..R, (nu c t : ℂ) * Complex.exp (I * (ω : ℂ) * (t : ℂ)) =
        (1 / (2 * (π : ℂ))) * ∫ x in (-1 : ℝ)..1, ∫ t in (-R)..R, H t x := by
      have hpt : ∀ t : ℝ, (nu c t : ℂ) * Complex.exp (I * (ω : ℂ) * (t : ℂ)) =
          (1 / (2 * (π : ℂ))) * ∫ x in (-1 : ℝ)..1, H t x := by
        intro t
        rw [nu_eq_complex_integral hc0 hc1 t, mul_assoc, ← intervalIntegral.integral_mul_const]
        refine congrArg ((1 / (2 * (π : ℂ))) * ·) (intervalIntegral.integral_congr fun x _ => ?_)
        dsimp only [H]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_swap_continuousOn hleR (by norm_num : (-1 : ℝ) ≤ 1) hH_cont]
    -- Evaluate inner integral ∫_{-R}^R exp(i(ω+x)t) dt = 2 sin(R(ω+x)) / (ω+x)
    have hinner : ∀ x ∈ uIcc (-1 : ℝ) 1,
        ∫ t in (-R)..R, H t x = 2 * g (x : ℂ) * Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) := by
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      dsimp only [H, g]
      rw [intervalIntegral.integral_const_mul]
      have hwx_ne : (ω : ℂ) + (x : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
      have hiwx_ne : I * ((ω : ℂ) + (x : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero hwx_ne
      have hd : ∀ t : ℝ, HasDerivAt
          (fun s : ℝ => Complex.exp (I * ((ω : ℂ) + (x : ℂ)) * (s : ℂ)) / (I * ((ω : ℂ) + (x : ℂ))))
          (Complex.exp (I * ((ω : ℂ) + (x : ℂ)) * (t : ℂ))) t := by
        intro t
        have hlin : HasDerivAt (fun w : ℂ => I * ((ω : ℂ) + (x : ℂ)) * w) (I * ((ω : ℂ) + (x : ℂ))) (t : ℂ) := by
          simpa using (hasDerivAt_id (t : ℂ)).const_mul (I * ((ω : ℂ) + (x : ℂ)))
        have hexp := ((Complex.hasDerivAt_exp _).comp (t : ℂ) hlin).div_const (I * ((ω : ℂ) + (x : ℂ)))
        exact hexp.comp_ofReal.congr_deriv (by field_simp [hiwx_ne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
      rw [Complex.sin]
      have he1 : I * ((ω : ℂ) + (x : ℂ)) * (R : ℂ) = (R : ℂ) * ((ω : ℂ) + (x : ℂ)) * I := by ring
      have he2 : I * ((ω : ℂ) + (x : ℂ)) * ((-R : ℝ) : ℂ) = -((R : ℂ) * ((ω : ℂ) + (x : ℂ)) * I) := by
        push_cast; ring
      have he3 : -((R : ℂ) * ((ω : ℂ) + (x : ℂ))) * I = -((R : ℂ) * ((ω : ℂ) + (x : ℂ)) * I) := by ring
      rw [he1, he2, he3]
      have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
      field_simp [hwx_ne, Complex.I_ne_zero]
      linear_combination F c (x : ℂ) * (Complex.exp ((R : ℂ) * ((ω : ℂ) + (x : ℂ)) * I) -
        Complex.exp (-((R : ℂ) * ((ω : ℂ) + (x : ℂ)) * I))) * hI2
    -- Split sin(R(ω + x)) = sin(Rω) cos(Rx) + cos(Rω) sin(Rx) and use IBP on both!
    -- Even better: shift sin(R(ω + x)) = sin(Rω) sin(Rx + π/2) ... or apply IBP directly to sin(R(ω + x))!
    have hcomb : ((∫ t in (-R)..R, nu c t * Real.cos (ω * t) : ℝ) : ℂ) =
        (1 / (π : ℂ)) * ∫ x in (-1 : ℝ)..1, g (x : ℂ) * Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) := by
      rw [hcomplex_eq, hstep1, intervalIntegral.integral_congr hinner]
      have hpull : ∫ x in (-1 : ℝ)..1, 2 * g (x : ℂ) * Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) =
          2 * ∫ x in (-1 : ℝ)..1, g (x : ℂ) * Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ => by ring
      rw [hpull, ← mul_assoc]
      have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      have h2pi : 1 / (2 * (π : ℂ)) * 2 = 1 / (π : ℂ) := by field_simp [hpi_ne]
      rw [h2pi]
    -- One integration by parts on ∫_{-1}^1 g(x) * sin(R*(ω+x)) dx!
    have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
    have hu : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => g (t : ℂ)) (deriv g (x : ℂ)) x :=
      fun x hx => hg_diff x (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)
    have hv : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -Complex.cos ((R : ℂ) * ((ω : ℂ) + (t : ℂ))) / (R : ℂ))
          (Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ)))) x := by
      intro x _
      have hlin : HasDerivAt (fun w : ℂ => (R : ℂ) * ((ω : ℂ) + w)) (R : ℂ) (x : ℂ) := by
        simpa using ((hasDerivAt_id (x : ℂ)).const_add (ω : ℂ)).const_mul (R : ℂ)
      have hcos := ((Complex.hasDerivAt_cos _).comp (x : ℂ) hlin).neg.div_const (R : ℂ)
      exact hcos.comp_ofReal.congr_deriv (by field_simp [hR_ne])
    have hu' : IntervalIntegrable (fun x : ℝ => deriv g (x : ℂ)) volume (-1) 1 :=
      (hg'_cont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
    have hv' : IntervalIntegrable (fun x : ℝ => Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ)))) volume (-1) 1 :=
      (Complex.continuous_sin.comp
        (continuous_const.mul (continuous_const.add Complex.continuous_ofReal))).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hcos_norm : ∀ x : ℝ, ‖-Complex.cos ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) / (R : ℂ)‖ ≤ 1 / R := by
      intro x
      rw [norm_div, norm_neg]
      have h1 : Complex.cos ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) = (Real.cos (R * (ω + x)) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_add]
      rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (le_of_lt hR)
    have hb1 : ‖g ((1 : ℝ) : ℂ) * (-Complex.cos ((R : ℂ) * ((ω : ℂ) + ((1 : ℝ) : ℂ))) / (R : ℂ))‖ ≤ M₀ / R := by
      rw [norm_mul]
      calc ‖g ((1 : ℝ) : ℂ)‖ * ‖-Complex.cos ((R : ℂ) * ((ω : ℂ) + ((1 : ℝ) : ℂ))) / (R : ℂ)‖
          ≤ M₀ * (1 / R) := mul_le_mul (hM₀ 1 ⟨by norm_num, le_rfl⟩) (hcos_norm 1) (norm_nonneg _) hM₀_nn
        _ = M₀ / R := by ring
    have hb2 : ‖g ((-1 : ℝ) : ℂ) * (-Complex.cos ((R : ℂ) * ((ω : ℂ) + ((-1 : ℝ) : ℂ))) / (R : ℂ))‖ ≤ M₀ / R := by
      rw [norm_mul]
      calc ‖g ((-1 : ℝ) : ℂ)‖ * ‖-Complex.cos ((R : ℂ) * ((ω : ℂ) + ((-1 : ℝ) : ℂ))) / (R : ℂ)‖
          ≤ M₀ * (1 / R) := mul_le_mul (hM₀ (-1) ⟨le_rfl, by norm_num⟩) (hcos_norm (-1)) (norm_nonneg _) hM₀_nn
        _ = M₀ / R := by ring
    have hb3 : ‖∫ x in (-1 : ℝ)..1, deriv g (x : ℂ) *
        (-Complex.cos ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) / (R : ℂ))‖ ≤ 2 * M₁ / R := by
      have h1 : ‖∫ x in (-1 : ℝ)..1, deriv g (x : ℂ) *
          (-Complex.cos ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) / (R : ℂ))‖ ≤ M₁ / R * |(1 : ℝ) - (-1)| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro x hx
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        rw [norm_mul]
        calc ‖deriv g (x : ℂ)‖ * ‖-Complex.cos ((R : ℂ) * ((ω : ℂ) + (x : ℂ))) / (R : ℂ)‖
            ≤ M₁ * (1 / R) := mul_le_mul (hM₁ x ⟨le_of_lt hx.1, hx.2⟩) (hcos_norm x) (norm_nonneg _) hM₁_nn
          _ = M₁ / R := by ring
      have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
      rw [h2] at h1
      have h3 : M₁ / R * 2 = 2 * M₁ / R := by ring
      linarith
    have hnorm_ibp : ‖∫ x in (-1 : ℝ)..1, g (x : ℂ) * Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ)))‖ ≤
        2 * (M₀ + M₁) / R := by
      rw [hibp]
      have hs1 := le_trans (norm_sub_le _ _) (add_le_add hb1 hb2)
      have hs2 := le_trans (norm_sub_le _ _) (add_le_add hs1 hb3)
      have hring : (M₀ / R + M₀ / R) + 2 * M₁ / R = 2 * (M₀ + M₁) / R := by ring
      exact hring ▸ hs2
    have hnorm_eq := congrArg norm hcomb
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hnorm_eq
    rw [hnorm_eq]
    calc 1 / π * ‖∫ x in (-1 : ℝ)..1, g (x : ℂ) * Complex.sin ((R : ℂ) * ((ω : ℂ) + (x : ℂ)))‖
        ≤ 1 / π * (2 * (M₀ + M₁) / R) :=
          mul_le_mul_of_nonneg_left hnorm_ibp (by positivity)
      _ ≤ (4 * (M₀ + M₁) / π) / R := by
          have hnn : 0 ≤ (M₀ + M₁) / (π * R) := by positivity
          have h1 : 1 / π * (2 * (M₀ + M₁) / R) = 2 * ((M₀ + M₁) / (π * R)) := by ring
          have h2 : (4 * (M₀ + M₁) / π) / R = 4 * ((M₀ + M₁) / (π * R)) := by ring
          linarith
  have hlim0 : Tendsto (fun R : ℝ => (4 * (M₀ + M₁) / π) / R) atTop (𝓝 0) := by
    have heq : (fun R : ℝ => (4 * (M₀ + M₁) / π) / R) = fun R : ℝ => (4 * (M₀ + M₁) / π) * R⁻¹ := by
      ext R; rw [div_eq_mul_inv]
    rw [heq]; simpa using tendsto_inv_atTop_zero.const_mul (4 * (M₀ + M₁) / π)
  have htend0 : Tendsto (fun R : ℝ => ∫ t in (-R)..R, nu c t * Real.cos (ω * t)) atTop (𝓝 0) :=
    squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun R hR => by
      rw [Real.norm_eq_abs]; exact hR_bound R (lt_of_lt_of_le zero_lt_one hR)⟩) hlim0
  exact tendsto_nhds_unique htend_full htend0

/-- For every `|ω| ≥ 1`, `∫ nu c t * cos(ω t) dt = 0`. -/
theorem integral_nu_mul_cos_eq_zero {c ω : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hω : 1 ≤ |ω|) :
    ∫ t : ℝ, nu c t * Real.cos (ω * t) = 0 := by
  -- Reduce to 1 ≤ ω by evenness of cos
  suffices hpos : ∀ u : ℝ, 1 ≤ u → ∫ t : ℝ, nu c t * Real.cos (u * t) = 0 by
    rcases le_or_gt 0 ω with h0 | h0
    · exact hpos ω (by rwa [abs_of_nonneg h0] at hω)
    · have heq : (fun t : ℝ => nu c t * Real.cos (ω * t)) = fun t : ℝ => nu c t * Real.cos ((-ω) * t) := by
        ext t; rw [neg_mul, Real.cos_neg]
      rw [heq]
      exact hpos (-ω) (by rwa [abs_of_neg h0] at hω)
  intro u hu
  rcases lt_or_eq_of_le hu with hgt | rfl
  · exact integral_nu_mul_cos_eq_zero_of_gt_one hc0 hc1 hgt
  · -- At u = 1, use continuity of u ↦ ∫ nu(t) cos(u t) dt via Dominated Convergence!
    have hcont : Continuous (fun u : ℝ => ∫ t : ℝ, nu c t * Real.cos (u * t)) := by
      refine MeasureTheory.continuous_of_dominated (bound := fun t => ‖nu c t‖) ?_ ?_ (integrable_nu hc0 hc1).norm ?_
      · intro u
        exact ((continuous_nu hc0 hc1).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
      · intro u
        filter_upwards with t
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        calc |nu c t| * |Real.cos (u * t)| ≤ |nu c t| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |nu c t| := mul_one _
      · filter_upwards with t
        exact continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    have hseq_tend : Tendsto (fun n : ℕ => (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hval_tend : Tendsto (fun n : ℕ => ∫ t : ℝ, nu c t * Real.cos (((1 : ℝ) + ((n : ℝ) + 1)⁻¹) * t))
        atTop (𝓝 (∫ t : ℝ, nu c t * Real.cos (1 * t))) :=
      (hcont.continuousAt.tendsto).comp hseq_tend
    have hzero : ∀ n : ℕ, ∫ t : ℝ, nu c t * Real.cos (((1 : ℝ) + ((n : ℝ) + 1)⁻¹) * t) = 0 := by
      intro n
      have hgt1 : (1 : ℝ) < 1 + ((n : ℝ) + 1)⁻¹ := by
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      exact integral_nu_mul_cos_eq_zero_of_gt_one hc0 hc1 hgt1
    simp_rw [hzero] at hval_tend
    exact tendsto_nhds_unique hval_tend tendsto_const_nhds

/-- High-pass orthogonality for complex exponentials: if `|ω| ≥ 1`, then for any `z : ℂ`,
`∫ nu c t * (z * exp(i ω t)).re dt = 0`. -/
lemma integral_nu_mul_cexp_re_eq_zero {c ω : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hω : 1 ≤ |ω|) (z : ℂ) :
    ∫ t : ℝ, nu c t * (z * Complex.exp (I * (ω : ℂ) * (t : ℂ))).re = 0 := by
  have hre : ∀ t : ℝ, nu c t * (z * Complex.exp (I * (ω : ℂ) * (t : ℂ))).re =
      z.re * (nu c t * Real.cos (ω * t)) - z.im * (nu c t * Real.sin (ω * t)) := by
    intro t
    have hexp : Complex.exp (I * (ω : ℂ) * (t : ℂ)) =
        (Real.cos (ω * t) : ℂ) + I * (Real.sin (ω * t) : ℂ) := by
      have harg : I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [hexp, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hre]
  have hint_cos : Integrable (fun t : ℝ => z.re * (nu c t * Real.cos (ω * t))) volume := by
    refine ((integrable_nu hc0 hc1).norm.const_mul |z.re|).mono'
      (continuous_const.mul ((continuous_nu hc0 hc1).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |z.re| * (|nu c t| * |Real.cos (ω * t)|) ≤ |z.re| * (|nu c t| * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)) (abs_nonneg _)
      _ = |z.re| * |nu c t| := by ring
  have hint_sin : Integrable (fun t : ℝ => z.im * (nu c t * Real.sin (ω * t))) volume := by
    refine ((integrable_nu hc0 hc1).norm.const_mul |z.im|).mono'
      (continuous_const.mul ((continuous_nu hc0 hc1).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    calc |z.im| * (|nu c t| * |Real.sin (ω * t)|) ≤ |z.im| * (|nu c t| * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)) (abs_nonneg _)
      _ = |z.im| * |nu c t| := by ring
  rw [MeasureTheory.integral_sub hint_cos hint_sin, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_nu_mul_cos_eq_zero hc0 hc1 hω,
    integral_nu_mul_sin_eq_zero hc0 hc1 ω]
  ring

/-! ### Section 2: Elementary spherical Bessel inequality (smooth unit-sphere curves) -/

/-- For any unit vectors `u, x` and tangent vector `y` (`Re ⟪x, y⟫ = 0`, `‖y‖ ≤ L`, `L > 0`),
`(Re ⟪u, x⟫)^2 + (Re ⟪u, y⟫ / L)^2 ≤ 1`. -/
lemma spherical_bessel_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u x y : H} {L : ℝ} (hu : ‖u‖ = 1) (hx : ‖x‖ = 1)
    (horth : RCLike.re ⟪x, y⟫_ℂ = 0) (hy : ‖y‖ ≤ L) (hL : 0 < L) :
    (RCLike.re ⟪u, x⟫_ℂ) ^ 2 + (RCLike.re ⟪u, y⟫_ℂ / L) ^ 2 ≤ 1 := by
  have hre_ofReal : ∀ (r : ℝ) (w : ℂ), RCLike.re ((r : ℂ) * w) = r * RCLike.re w := fun r w => by
    change ((r : ℂ) * w).re = r * w.re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  by_cases hy0 : y = 0
  · subst hy0
    simp only [inner_zero_right, map_zero, zero_div, zero_pow two_ne_zero, add_zero]
    have hcs : |RCLike.re ⟪u, x⟫_ℂ| ≤ 1 := by
      calc |RCLike.re ⟪u, x⟫_ℂ| ≤ ‖⟪u, x⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
        _ = 1 := by rw [hu, hx, mul_one]
    have hsq := sq_le_sq' (by linarith [abs_le.mp hcs]) (abs_le.mp hcs).2
    simpa using hsq
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set a : ℝ := RCLike.re ⟪u, x⟫_ℂ
    set b : ℝ := RCLike.re ⟪u, y⟫_ℂ / ‖y‖ ^ 2
    let w : H := u - (a : ℂ) • x - (b : ℂ) • y
    have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    have hexpand : ‖w‖ ^ 2 = 1 - a ^ 2 - (RCLike.re ⟪u, y⟫_ℂ) ^ 2 / ‖y‖ ^ 2 := by
      have h1 : ‖w‖ ^ 2 = ‖u - (a : ℂ) • x‖ ^ 2 - 2 * RCLike.re ⟪u - (a : ℂ) • x, (b : ℂ) • y⟫_ℂ +
          ‖(b : ℂ) • y‖ ^ 2 := by
        simpa [w] using @norm_sub_sq ℂ H _ _ _ (u - (a : ℂ) • x) ((b : ℂ) • y)
      have h2 : ‖u - (a : ℂ) • x‖ ^ 2 = 1 - a ^ 2 := by
        rw [@norm_sub_sq ℂ H _ _ _ u ((a : ℂ) • x), hu, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, hx, mul_one, sq_abs, inner_smul_right, hre_ofReal]
        dsimp only [a]; ring
      have h3 : RCLike.re ⟪u - (a : ℂ) • x, (b : ℂ) • y⟫_ℂ = b * RCLike.re ⟪u, y⟫_ℂ := by
        rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal, map_sub, hre_ofReal, hre_ofReal, hre_ofReal, horth]
        ring
      have h4 : ‖(b : ℂ) • y‖ ^ 2 = b ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [h1, h2, h3, h4]
      dsimp only [b]
      have hy2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hy_pos)
      field_simp [hy2]
      ring
    have hstep1 : a ^ 2 + (RCLike.re ⟪u, y⟫_ℂ) ^ 2 / ‖y‖ ^ 2 ≤ 1 := by linarith
    have hL2 : ‖y‖ ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hy
    have hdiv : (RCLike.re ⟪u, y⟫_ℂ / L) ^ 2 ≤ (RCLike.re ⟪u, y⟫_ℂ) ^ 2 / ‖y‖ ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hy_pos 2) hL2
    linarith

/-- If `x : ℝ → H` is a smooth curve of unit vectors with `HasDerivAt x x' t`,
then `Re ⟪x t, x'⟫ = 0`. -/
lemma re_inner_eq_zero_of_const_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x : ℝ → H} {x' : H} {t : ℝ} (hunit : ∀ s : ℝ, ‖x s‖ = 1) (hd : HasDerivAt x x' t) :
    RCLike.re ⟪x t, x'⟫_ℂ = 0 := by
  have hslope : Tendsto (fun s : ℝ => (s - t)⁻¹ • (x s - x t)) (𝓝[≠] t) (𝓝 x') := by
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have heq : slope x t = fun s : ℝ => (s - t)⁻¹ • (x s - x t) := by
      ext s; simp [slope_def_module, vsub_eq_sub]
    rwa [heq] at hd
  have hzero_on : ∀ s : ℝ, s ≠ t →
      2 * RCLike.re ⟪x t, (s - t)⁻¹ • (x s - x t)⟫_ℂ +
        (s - t) * ‖(s - t)⁻¹ • (x s - x t)‖ ^ 2 = 0 := by
    intro s hs
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hs
    have hnorm0 : ‖x s - x t‖ ^ 2 + 2 * RCLike.re ⟪x t, x s - x t⟫_ℂ = 0 := by
      have hadd := @norm_add_sq ℂ H _ _ _ (x t) (x s - x t)
      have hsum : x t + (x s - x t) = x s := add_sub_cancel _ _
      rw [hsum, hunit s, hunit t] at hadd
      linarith
    have hsmul_re : RCLike.re ⟪x t, (s - t)⁻¹ • (x s - x t)⟫_ℂ =
        (s - t)⁻¹ * RCLike.re ⟪x t, x s - x t⟫_ℂ := by
      have hcoe : ((s - t)⁻¹ : ℝ) • (x s - x t) = (((s - t)⁻¹ : ℝ) : ℂ) • (x s - x t) := by
        rw [← Complex.coe_algebraMap, algebraMap_smul]
      rw [hcoe, inner_smul_right]
      change ((((s - t)⁻¹ : ℝ) : ℂ) * ⟪x t, x s - x t⟫_ℂ).re = (s - t)⁻¹ * (⟪x t, x s - x t⟫_ℂ).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hsmul_norm : ‖(s - t)⁻¹ • (x s - x t)‖ ^ 2 = ((s - t)⁻¹) ^ 2 * ‖x s - x t‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsmul_re, hsmul_norm]
    have hcomb : 2 * ((s - t)⁻¹ * RCLike.re ⟪x t, x s - x t⟫_ℂ) +
        (s - t) * (((s - t)⁻¹) ^ 2 * ‖x s - x t‖ ^ 2) =
        (s - t)⁻¹ * (‖x s - x t‖ ^ 2 + 2 * RCLike.re ⟪x t, x s - x t⟫_ℂ) := by
      field_simp [hst]; ring
    rw [hcomb, hnorm0, mul_zero]
  have htend1 : Tendsto (fun s : ℝ => 2 * RCLike.re ⟪x t, (s - t)⁻¹ • (x s - x t)⟫_ℂ +
      (s - t) * ‖(s - t)⁻¹ • (x s - x t)‖ ^ 2) (𝓝[≠] t) (𝓝 (2 * RCLike.re ⟪x t, x'⟫_ℂ + 0 * ‖x'‖ ^ 2)) := by
    have hre_t : Tendsto (fun s : ℝ => 2 * RCLike.re ⟪x t, (s - t)⁻¹ • (x s - x t)⟫_ℂ) (𝓝[≠] t)
        (𝓝 (2 * RCLike.re ⟪x t, x'⟫_ℂ)) :=
      ((Complex.continuous_re.comp (innerSL ℂ (x t)).continuous).continuousAt.tendsto.comp hslope).const_mul 2
    have hsub_t : Tendsto (fun s : ℝ => s - t) (𝓝[≠] t) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 (t - t)) :=
        (continuous_id.sub continuous_const).continuousAt.tendsto
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hnorm_t : Tendsto (fun s : ℝ => ‖(s - t)⁻¹ • (x s - x t)‖ ^ 2) (𝓝[≠] t) (𝓝 (‖x'‖ ^ 2)) :=
      ((continuous_norm.pow 2).continuousAt.tendsto).comp hslope
    exact hre_t.add (hsub_t.mul hnorm_t)
  have htend0 : Tendsto (fun s : ℝ => 2 * RCLike.re ⟪x t, (s - t)⁻¹ • (x s - x t)⟫_ℂ +
      (s - t) * ‖(s - t)⁻¹ • (x s - x t)‖ ^ 2) (𝓝[≠] t) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hzero_on s hs).symm
  have huniq := tendsto_nhds_unique htend1 htend0
  linarith

/-- `Re ⟪x, x⟫_ℂ = ‖x‖^2` on any complex inner product space. -/
lemma re_inner_self_eq_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    Complex.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Finite-sum integrability helper on `ℝ`. -/
lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ => ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero ℝ ℝ volume)
  | insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) volume :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x : ℝ => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

/-- Integral of a finite sum of integrable functions on `ℝ`. -/
lemma integral_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) volume := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) volume :=
      integrable_finset_sum' s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x : ℝ => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, MeasureTheory.integral_add hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ### Section 3: Finite-dimensional self-adjoint spectral calculus and unitary groups -/

section SpectralCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Self-adjointness of a bounded linear operator `A : H →L[ℂ] H`. -/
def IsSelfAdjointCLM (A : H →L[ℂ] H) : Prop := ContinuousLinearMap.adjoint A = A

lemma IsSelfAdjointCLM.inner_right {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (x y : H) :
    ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_right A x y, hA]

lemma IsSelfAdjointCLM.isSymmetric {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    A.toLinearMap.IsSymmetric := fun x y => (hA.inner_right x y).symm

lemma IsSelfAdjointCLM.add {A B : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (hB : IsSelfAdjointCLM B) :
    IsSelfAdjointCLM (A + B) := by
  unfold IsSelfAdjointCLM at *; rw [map_add, hA, hB]

lemma IsSelfAdjointCLM.sub {A B : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (hB : IsSelfAdjointCLM B) :
    IsSelfAdjointCLM (A - B) := by
  unfold IsSelfAdjointCLM at *; rw [map_sub, hA, hB]

lemma IsSelfAdjointCLM.real_smul {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (r : ℝ) :
    IsSelfAdjointCLM ((r : ℂ) • A) := by
  unfold IsSelfAdjointCLM at *
  rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, hA]

/-- Orthonormal eigenbasis of a self-adjoint operator `A` on finite-dimensional `H`. -/
def eigBasis {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  hA.isSymmetric.eigenvectorBasis rfl

/-- Real eigenvalues of a self-adjoint operator `A` on finite-dimensional `H`. -/
def eigVal {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    Fin (Module.finrank ℂ H) → ℝ :=
  hA.isSymmetric.eigenvalues rfl

lemma apply_eigBasis {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (i : Fin (Module.finrank ℂ H)) :
    A (eigBasis hA i) = (eigVal hA i : ℂ) • eigBasis hA i :=
  hA.isSymmetric.apply_eigenvectorBasis rfl i

lemma inner_eigBasis_self {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (i : Fin (Module.finrank ℂ H)) :
    ⟪eigBasis hA i, eigBasis hA i⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, (eigBasis hA).orthonormal.1 i]; simp

/-- Spectral projection `E_A(S)` onto the eigenspaces with eigenvalue in `S : Set ℝ`. -/
def spectralProj {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ) : H →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, if eigVal hA i ∈ S then ⟪eigBasis hA i, x⟫_ℂ • eigBasis hA i else 0
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [inner_add_right, add_smul]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [inner_smul_right, smul_smul] }

lemma spectralProj_apply {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ) (x : H) :
    spectralProj hA S x = ∑ i, if eigVal hA i ∈ S then ⟪eigBasis hA i, x⟫_ℂ • eigBasis hA i else 0 :=
  rfl

lemma spectralProj_apply_eigBasis {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ)
    (j : Fin (Module.finrank ℂ H)) :
    spectralProj hA S (eigBasis hA j) = if eigVal hA j ∈ S then eigBasis hA j else 0 := by
  rw [spectralProj_apply]
  rw [Finset.sum_eq_single j]
  · simp [inner_eigBasis_self hA j]
  · intro i _ hij
    have horth : ⟪eigBasis hA i, eigBasis hA j⟫_ℂ = 0 := (eigBasis hA).orthonormal.2 hij
    simp [horth]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma inner_eigBasis_spectralProj {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ)
    (i : Fin (Module.finrank ℂ H)) (x : H) :
    ⟪eigBasis hA i, spectralProj hA S x⟫_ℂ = if eigVal hA i ∈ S then ⟪eigBasis hA i, x⟫_ℂ else 0 := by
  rw [spectralProj_apply, inner_sum]
  rw [Finset.sum_eq_single i]
  · split_ifs
    · rw [inner_smul_right, inner_eigBasis_self hA i, mul_one]
    · simp
  · intro j _ hji
    split_ifs
    · rw [inner_smul_right, (eigBasis hA).orthonormal.2 (Ne.symm hji), mul_zero]
    · simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma spectralProj_isOrthoProj {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ) :
    IsOrthoProj (spectralProj hA S) := by
  constructor
  · ext x
    change spectralProj hA S (spectralProj hA S x) = spectralProj hA S x
    conv_lhs => rw [spectralProj_apply]
    conv_rhs => rw [spectralProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eigBasis_spectralProj]
    split_ifs <;> simp
  · ext y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    conv_lhs => rw [spectralProj_apply]
    conv_rhs => rw [spectralProj_apply]
    rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
    · simp

lemma spectralProj_congr_op {A B : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (hB : IsSelfAdjointCLM B)
    (hAB : A = B) (S : Set ℝ) : spectralProj hA S = spectralProj hB S := by
  subst hAB; rfl

lemma spectralProj_comm {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ) :
    spectralProj hA S * A = A * spectralProj hA S := by
  classical
  ext x
  change spectralProj hA S (A x) = A (spectralProj hA S x)
  rw [spectralProj_apply, spectralProj_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [map_smul, apply_eigBasis hA i, smul_smul, mul_comm]
    congr 1
    calc ⟪eigBasis hA i, A x⟫_ℂ = ⟪A (eigBasis hA i), x⟫_ℂ := (hA.isSymmetric _ _).symm
      _ = ⟪(eigVal hA i : ℂ) • eigBasis hA i, x⟫_ℂ := by rw [apply_eigBasis hA i]
      _ = (eigVal hA i : ℂ) * ⟪eigBasis hA i, x⟫_ℂ := by rw [inner_smul_left, Complex.conj_ofReal]
  · simp

lemma spectralProj_compl {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ) :
    spectralProj hA Sᶜ = 1 - spectralProj hA S := by
  ext x
  change spectralProj hA Sᶜ x = x - spectralProj hA S x
  have hsum : spectralProj hA Sᶜ x + spectralProj hA S x = x := by
    rw [spectralProj_apply, spectralProj_apply, ← Finset.sum_add_distrib]
    conv_rhs => rw [← (eigBasis hA).sum_repr' x]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : eigVal hA i ∈ S <;> simp [Set.mem_compl_iff, hi]
  exact eq_sub_of_add_eq hsum

lemma spectralProj_eq_of_eig_iff {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) {S T : Set ℝ}
    (h : ∀ i, eigVal hA i ∈ S ↔ eigVal hA i ∈ T) :
    spectralProj hA S = spectralProj hA T := by
  classical
  ext x
  rw [spectralProj_apply, spectralProj_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : eigVal hA i ∈ S
  · simp [hi, (h i).mp hi]
  · simp [hi, mt (h i).mpr hi]

/-- Unitary group `U_A(t) = exp(i t A)` defined directly via the eigenbasis of `A`. -/
def unitaryGroup {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (t : ℝ) : H →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∑ i, (Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, x⟫_ℂ) • eigBasis hA i
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_smul_right, smul_smul]; ring_nf }

lemma unitaryGroup_apply {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (t : ℝ) (x : H) :
    unitaryGroup hA t x =
      ∑ i, (Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, x⟫_ℂ) • eigBasis hA i :=
  rfl

lemma inner_eigBasis_unitaryGroup {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (t : ℝ)
    (i : Fin (Module.finrank ℂ H)) (x : H) :
    ⟪eigBasis hA i, unitaryGroup hA t x⟫_ℂ =
      Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, x⟫_ℂ := by
  rw [unitaryGroup_apply, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_smul_right, inner_eigBasis_self hA i, mul_one]
  · intro j _ hji
    rw [inner_smul_right, (eigBasis hA).orthonormal.2 (Ne.symm hji), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma unitaryGroup_zero {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    unitaryGroup hA 0 = 1 := by
  ext x
  change unitaryGroup hA 0 x = x
  rw [unitaryGroup_apply]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
  exact (eigBasis hA).sum_repr' x

lemma unitaryGroup_add {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (s t : ℝ) :
    unitaryGroup hA (s + t) = unitaryGroup hA s * unitaryGroup hA t := by
  ext x
  change unitaryGroup hA (s + t) x = unitaryGroup hA s (unitaryGroup hA t x)
  rw [unitaryGroup_apply, unitaryGroup_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_eigBasis_unitaryGroup, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma unitaryGroup_isometry {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (t : ℝ) (x : H) :
    ‖unitaryGroup hA t x‖ = ‖x‖ := by
  have hsq : ‖unitaryGroup hA t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← (eigBasis hA).sum_sq_norm_inner_right (unitaryGroup hA t x),
      ← (eigBasis hA).sum_sq_norm_inner_right x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eigBasis_unitaryGroup, norm_mul]
    have hexp : ‖Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hexp, one_mul]
  nlinarith [norm_nonneg (unitaryGroup hA t x), norm_nonneg x]

lemma unitaryGroup_adjoint {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (t : ℝ) :
    ContinuousLinearMap.adjoint (unitaryGroup hA t) = unitaryGroup hA (-t) := by
  ext y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h1 := (eigBasis hA).sum_inner_mul_inner (unitaryGroup hA t x) y
  have h2 := (eigBasis hA).sum_inner_mul_inner x (unitaryGroup hA (-t) y)
  rw [← h1, ← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (unitaryGroup hA t x) (eigBasis hA i), inner_eigBasis_unitaryGroup,
    inner_eigBasis_unitaryGroup, map_mul, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (I * (t : ℂ) * (eigVal hA i : ℂ)) =
      I * ((-t : ℝ) : ℂ) * (eigVal hA i : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hconj, inner_conj_symm x (eigBasis hA i)]
  ring

lemma unitaryGroup_hasDerivAt {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (x : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryGroup hA s x) (I • A (unitaryGroup hA t x)) t := by
  have hfun : (fun s : ℝ => unitaryGroup hA s x) =
      fun s : ℝ => ∑ i, (Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, x⟫_ℂ) • eigBasis hA i :=
    rfl
  rw [hfun]
  have hterm : ∀ i : Fin (Module.finrank ℂ H),
      HasDerivAt (fun s : ℝ => (Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, x⟫_ℂ) • eigBasis hA i)
        ((I * (eigVal hA i : ℂ) * (Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, x⟫_ℂ)) • eigBasis hA i) t := by
    intro i
    have hlin : HasDerivAt (fun w : ℂ => I * w * (eigVal hA i : ℂ)) (I * (eigVal hA i : ℂ)) (t : ℂ) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((hasDerivAt_id (t : ℂ)).const_mul I).mul_const (eigVal hA i : ℂ)
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ)))
        (Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ)) * (I * (eigVal hA i : ℂ))) t :=
      ((Complex.hasDerivAt_exp _).comp (t : ℂ) hlin).comp_ofReal
    have hmul := (hexp.mul_const ⟪eigBasis hA i, x⟫_ℂ).smul_const (eigBasis hA i)
    refine hmul.congr_deriv ?_
    congr 1; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  refine hsum.congr_deriv ?_
  rw [unitaryGroup_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, apply_eigBasis hA i, smul_smul, smul_smul]
  congr 1; ring

/-- If `Q` commutes with `A`, then `Q` commutes with `unitaryGroup hA t` for all `t : ℝ`. -/
lemma unitaryGroup_comm_of_comm {A Q : H →L[ℂ] H} (hA : IsSelfAdjointCLM A)
    (hcomm : Q * A = A * Q) (t : ℝ) :
    Q * unitaryGroup hA t = unitaryGroup hA t * Q := by
  have hconst : ∀ x : H, unitaryGroup hA (-t) (Q (unitaryGroup hA t x)) = Q x := by
    intro x
    let g : ℝ → H := fun s => unitaryGroup hA (-s) (Q (unitaryGroup hA s x))
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      -- Expand g(s) in the eigenbasis of A and differentiate term-by-term!
      have hg_eq : g = fun r : ℝ =>
          ∑ i, (Complex.exp (I * ((-r : ℝ) : ℂ) * (eigVal hA i : ℂ)) *
            ⟪eigBasis hA i, Q (unitaryGroup hA r x)⟫_ℂ) • eigBasis hA i := rfl
      rw [hg_eq]
      have hterm : ∀ i : Fin (Module.finrank ℂ H),
          HasDerivAt (fun r : ℝ => (Complex.exp (I * ((-r : ℝ) : ℂ) * (eigVal hA i : ℂ)) *
            ⟪eigBasis hA i, Q (unitaryGroup hA r x)⟫_ℂ) • eigBasis hA i) 0 s := by
        intro i
        have he1 : HasDerivAt (fun r : ℝ => Complex.exp (I * ((-r : ℝ) : ℂ) * (eigVal hA i : ℂ)))
            (-(I * (eigVal hA i : ℂ)) * Complex.exp (I * ((-s : ℝ) : ℂ) * (eigVal hA i : ℂ))) s := by
          have hlin : HasDerivAt (fun w : ℂ => I * (-w) * (eigVal hA i : ℂ)) (-(I * (eigVal hA i : ℂ))) (s : ℂ) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              (((hasDerivAt_id (s : ℂ)).neg).const_mul I).mul_const (eigVal hA i : ℂ)
          have hc := ((Complex.hasDerivAt_exp _).comp (s : ℂ) hlin).comp_ofReal
          dsimp only [Function.comp_def] at hc
          have hfn : (fun r : ℝ => Complex.exp (I * (-(r : ℂ)) * (eigVal hA i : ℂ))) =
              fun r : ℝ => Complex.exp (I * ((-r : ℝ) : ℂ) * (eigVal hA i : ℂ)) := by
            ext r; simp
          rw [hfn] at hc
          exact hc.congr_deriv (by push_cast; ring)
        have hQ_deriv : HasDerivAt (fun r : ℝ => Q (unitaryGroup hA r x))
            (Q (I • A (unitaryGroup hA s x))) s :=
          (Q.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (unitaryGroup_hasDerivAt hA x s)
        have hinner_deriv : HasDerivAt (fun r : ℝ => ⟪eigBasis hA i, Q (unitaryGroup hA r x)⟫_ℂ)
            ⟪eigBasis hA i, Q (I • A (unitaryGroup hA s x))⟫_ℂ s :=
          ((innerSL ℂ (eigBasis hA i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hQ_deriv
        have hinner_val : ⟪eigBasis hA i, Q (I • A (unitaryGroup hA s x))⟫_ℂ =
            I * (eigVal hA i : ℂ) * ⟪eigBasis hA i, Q (unitaryGroup hA s x)⟫_ℂ := by
          rw [map_smul, inner_smul_right]
          have hQA : Q (A (unitaryGroup hA s x)) = A (Q (unitaryGroup hA s x)) := by
            change (Q * A) (unitaryGroup hA s x) = (A * Q) (unitaryGroup hA s x)
            rw [hcomm]
          rw [hQA, hA.inner_right, apply_eigBasis hA i, inner_smul_left, Complex.conj_ofReal]
          ring
        rw [hinner_val] at hinner_deriv
        have hprod := (he1.mul hinner_deriv).smul_const (eigBasis hA i)
        refine hprod.congr_deriv ?_
        have h0 : -(I * (eigVal hA i : ℂ)) * Complex.exp (I * ((-s : ℝ) : ℂ) * (eigVal hA i : ℂ)) *
              ⟪eigBasis hA i, Q (unitaryGroup hA s x)⟫_ℂ +
            Complex.exp (I * ((-s : ℝ) : ℂ) * (eigVal hA i : ℂ)) *
              (I * (eigVal hA i : ℂ) * ⟪eigBasis hA i, Q (unitaryGroup hA s x)⟫_ℂ) = 0 := by ring
        rw [h0, zero_smul]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
      simpa using hsum
    have heq := is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) t 0
    simpa [g, unitaryGroup_zero] using heq
  ext x
  change Q (unitaryGroup hA t x) = unitaryGroup hA t (Q x)
  calc Q (unitaryGroup hA t x)
      = (unitaryGroup hA t * unitaryGroup hA (-t)) (Q (unitaryGroup hA t x)) := by
          rw [← unitaryGroup_add, add_neg_cancel, unitaryGroup_zero]; rfl
    _ = unitaryGroup hA t (unitaryGroup hA (-t) (Q (unitaryGroup hA t x))) := rfl
    _ = unitaryGroup hA t (Q x) := by rw [hconst x]

/-- Derivative of the interaction-picture unitary curve `t ↦ U_A(t) U_H(-t) x`. -/
lemma hasDerivAt_interaction {A H_op : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hH : IsSelfAdjointCLM H_op) (x : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryGroup hA s (unitaryGroup hH (-s) x))
      ((-I) • unitaryGroup hA t ((H_op - A) (unitaryGroup hH (-t) x))) t := by
  -- Expand in the eigenbasis of A and differentiate each coordinate!
  have hfun : (fun s : ℝ => unitaryGroup hA s (unitaryGroup hH (-s) x)) =
      fun s : ℝ => ∑ i, (Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ)) *
        ⟪eigBasis hA i, unitaryGroup hH (-s) x⟫_ℂ) • eigBasis hA i := rfl
  rw [hfun]
  have hUH_neg : HasDerivAt (fun s : ℝ => unitaryGroup hH (-s) x)
      ((-I) • H_op (unitaryGroup hH (-t) x)) t := by
    have h1 := (unitaryGroup_hasDerivAt hH x (-t)).scomp t (hasDerivAt_neg t)
    dsimp only [Function.comp_def] at h1
    exact h1.congr_deriv (by simp [neg_smul])
  have hterm : ∀ i : Fin (Module.finrank ℂ H),
      HasDerivAt (fun s : ℝ => (Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ)) *
        ⟪eigBasis hA i, unitaryGroup hH (-s) x⟫_ℂ) • eigBasis hA i)
        (((-I) * (Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ)) *
          ⟪eigBasis hA i, (H_op - A) (unitaryGroup hH (-t) x)⟫_ℂ)) • eigBasis hA i) t := by
    intro i
    have he1 : HasDerivAt (fun s : ℝ => Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ)))
        (I * (eigVal hA i : ℂ) * Complex.exp (I * (t : ℂ) * (eigVal hA i : ℂ))) t := by
      have hlin : HasDerivAt (fun w : ℂ => I * w * (eigVal hA i : ℂ)) (I * (eigVal hA i : ℂ)) (t : ℂ) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id (t : ℂ)).const_mul I).mul_const (eigVal hA i : ℂ)
      exact (((Complex.hasDerivAt_exp _).comp (t : ℂ) hlin).comp_ofReal).congr_deriv (by ring)
    have hinner : HasDerivAt (fun s : ℝ => ⟪eigBasis hA i, unitaryGroup hH (-s) x⟫_ℂ)
        ((-I) * ⟪eigBasis hA i, H_op (unitaryGroup hH (-t) x)⟫_ℂ) t := by
      have h1 := ((innerSL ℂ (eigBasis hA i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hUH_neg
      dsimp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply] at h1
      simpa [inner_smul_right] using h1
    have hprod := (he1.mul hinner).smul_const (eigBasis hA i)
    refine hprod.congr_deriv ?_
    congr 1
    have hsub : ⟪eigBasis hA i, (H_op - A) (unitaryGroup hH (-t) x)⟫_ℂ =
        ⟪eigBasis hA i, H_op (unitaryGroup hH (-t) x)⟫_ℂ -
          (eigVal hA i : ℂ) * ⟪eigBasis hA i, unitaryGroup hH (-t) x⟫_ℂ := by
      change ⟪eigBasis hA i, H_op (unitaryGroup hH (-t) x) - A (unitaryGroup hH (-t) x)⟫_ℂ = _
      rw [inner_sub_right, hA.inner_right, apply_eigBasis hA i, inner_smul_left, Complex.conj_ofReal]
    rw [hsub]; ring
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  refine hsum.congr_deriv ?_
  conv_rhs => rw [unitaryGroup_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]

/-! ### Section 4: Theorem 2 — Sharp Nonlinear Bhatia–Davis–McIntosh `sin Θ` Theorem -/

/-- **Theorem 2 (Sharp Nonlinear Bhatia–Davis–McIntosh `sin Θ` Theorem)**:
For any self-adjoint operators `A, H_op` on a finite-dimensional complex Hilbert space `H`,
sets `E₁, E₂ ⊆ ℝ` with separation `δ > 0` (`∀ λ ∈ E₁, ∀ μ ∈ E₂, δ ≤ |λ - μ|`),
whenever `‖H_op - A‖ ≤ δ`,
`‖E_A(E₁) * E_H(E₂)‖ ≤ sin(π / 2 * (‖H_op - A‖ / δ))`. -/
theorem sharp_nonlinear_bdm {A H_op : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hH : IsSelfAdjointCLM H_op)
    {E₁ E₂ : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ lam ∈ E₁, ∀ μ ∈ E₂, δ ≤ |lam - μ|)
    (hV_le : ‖H_op - A‖ ≤ δ) :
    ‖spectralProj hA E₁ * spectralProj hH E₂‖ ≤ Real.sin (π / 2 * (‖H_op - A‖ / δ)) := by
  set P₁ := spectralProj hA E₁
  set P₂ := spectralProj hH E₂
  have hP₁ : IsOrthoProj P₁ := spectralProj_isOrthoProj hA E₁
  have hP₂ : IsOrthoProj P₂ := spectralProj_isOrthoProj hH E₂
  set c : ℝ := ‖H_op - A‖ / δ
  -- Handle boundary cases c = 0 and c = 1 directly!
  by_cases hV0 : ‖H_op - A‖ = 0
  · have hEq : H_op = A := sub_eq_zero.mp (norm_eq_zero.mp hV0)
    subst hEq
    have hc0 : c = 0 := by simp [c]
    rw [hc0, mul_zero, Real.sin_zero]
    have hprod0 : spectralProj hA E₁ * spectralProj hH E₂ = 0 := by
      ext v
      apply ext_inner_left ℂ
      intro u
      change ⟪u, (spectralProj hA E₁ * spectralProj hH E₂) v⟫_ℂ = ⟪u, (0 : H)⟫_ℂ
      rw [inner_zero_right]
      have h1 : ⟪u, (spectralProj hA E₁ * spectralProj hH E₂) v⟫_ℂ =
          ⟪spectralProj hA E₁ u, spectralProj hH E₂ v⟫_ℂ := by
        change ⟪u, spectralProj hA E₁ (spectralProj hH E₂ v)⟫_ℂ = _
        have hadj := ContinuousLinearMap.adjoint_inner_right (spectralProj hA E₁) u (spectralProj hH E₂ v)
        rw [(spectralProj_isOrthoProj hA E₁).selfAdj] at hadj
        exact hadj
      rw [h1]
      classical
      rw [spectralProj_apply, spectralProj_apply, sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hi hj
      · rw [inner_smul_left, inner_smul_right]
        have hne : (eigVal hA i : ℂ) ≠ (eigVal hH j : ℂ) := by
          intro heq
          have hreal : eigVal hA i = eigVal hH j := Complex.ofReal_injective heq
          have hdist := hsep _ hi _ hj
          rw [hreal, sub_self, abs_zero] at hdist; linarith
        have horth : ⟪eigBasis hA i, eigBasis hH j⟫_ℂ = 0 := by
          have hsym := (hA.inner_right (eigBasis hA i) (eigBasis hH j)).symm
          rw [apply_eigBasis hA i, apply_eigBasis hH j, inner_smul_left, inner_smul_right,
            Complex.conj_ofReal] at hsym
          have hdiff : ((eigVal hA i : ℂ) - (eigVal hH j : ℂ)) * ⟪eigBasis hA i, eigBasis hH j⟫_ℂ = 0 := by
            linear_combination hsym
          exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
        rw [horth, mul_zero, mul_zero]
      · simp
      · simp
      · simp
    rw [hprod0, norm_zero]
  by_cases hV1 : ‖H_op - A‖ = δ
  · have hc1_eq : c = 1 := by simp only [c, hV1, div_self (ne_of_gt hδ)]
    rw [hc1_eq, mul_one, Real.sin_pi_div_two]
    calc ‖P₁ * P₂‖ ≤ ‖P₁‖ * ‖P₂‖ := ContinuousLinearMap.opNorm_comp_le P₁ P₂
      _ ≤ 1 * 1 := mul_le_mul hP₁.opNorm_le_one hP₂.opNorm_le_one (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- Main case: 0 < c < 1!
  have hc0 : 0 < c := div_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hV0)) hδ
  have hc1 : c < 1 := (div_lt_one hδ).mpr (lt_of_le_of_ne hV_le hV1)
  have hsin_nn : 0 ≤ Real.sin (π / 2 * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  -- Bound ‖P₁ (P₂ v)‖ ≤ sin(π c / 2) * ‖v‖ for all v
  apply ContinuousLinearMap.opNorm_le_bound _ hsin_nn
  intro v
  by_cases hv : (P₁ * P₂) v = 0
  · rw [hv, norm_zero]; exact mul_nonneg hsin_nn (norm_nonneg v)
  have hP2v_ne : P₂ v ≠ 0 := by
    intro h0; apply hv; change P₁ (P₂ v) = 0; rw [h0, map_zero]
  set r₁ : ℝ := ‖(P₁ * P₂) v‖
  set r₂ : ℝ := ‖P₂ v‖
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hv
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr hP2v_ne
  set u : H := (r₁⁻¹ : ℂ) • (P₁ * P₂) v
  set w : H := (r₂⁻¹ : ℂ) • P₂ v
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁]
    exact inv_mul_cancel₀ (ne_of_gt hr₁)
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂]
    exact inv_mul_cancel₀ (ne_of_gt hr₂)
  have hP1u : P₁ u = u := by
    simp only [u, map_smul]; congr 1
    change (P₁ * P₁ * P₂) v = (P₁ * P₂) v; rw [hP₁.idem]
  have hP2w : P₂ w = w := by
    simp only [w, map_smul]; congr 1
    change (P₂ * P₂) v = P₂ v; rw [hP₂.idem]
  have hre_uw : RCLike.re ⟪u, w⟫_ℂ = r₁ / r₂ := by
    have h1 : ⟪(P₁ * P₂) v, P₂ v⟫_ℂ = ((r₁ ^ 2 : ℝ) : ℂ) := by
      calc ⟪P₁ (P₂ v), P₂ v⟫_ℂ = ⟪P₁ (P₁ (P₂ v)), P₂ v⟫_ℂ := by
            change ⟪P₁ (P₂ v), P₂ v⟫_ℂ = ⟪(P₁ * P₁) (P₂ v), P₂ v⟫_ℂ; rw [hP₁.idem]
        _ = ⟪P₁ (P₂ v), (ContinuousLinearMap.adjoint P₁) (P₂ v)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right P₁ _ _).symm
        _ = ⟪(P₁ * P₂) v, (P₁ * P₂) v⟫_ℂ := by rw [hP₁.selfAdj]; rfl
        _ = (r₁ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
        _ = ((r₁ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ 2).symm
    simp only [u, w, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, h1]
    have hre_calc : RCLike.re ((r₂⁻¹ : ℂ) * ((r₁⁻¹ : ℂ) * ((r₁ ^ 2 : ℝ) : ℂ))) = r₂⁻¹ * (r₁⁻¹ * r₁ ^ 2) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; rfl
    rw [hre_calc]
    field_simp [ne_of_gt hr₁, ne_of_gt hr₂]
  -- Define φ(t) = Re ⟪u, U_A(t/δ) U_H(-t/δ) w⟫ and apply Theorem 1!
  let xcurve : ℝ → H := fun t => unitaryGroup hA (t / δ) (unitaryGroup hH (-(t / δ)) w)
  let φ : ℝ → ℝ := fun t => RCLike.re ⟪u, xcurve t⟫_ℂ
  have hx_unit : ∀ t : ℝ, ‖xcurve t‖ = 1 := fun t => by
    dsimp only [xcurve]
    rw [unitaryGroup_isometry, unitaryGroup_isometry, hw_norm]
  have hx_deriv : ∀ t : ℝ, HasDerivAt xcurve
      (((-I) / (δ : ℂ)) • unitaryGroup hA (t / δ) ((H_op - A) (unitaryGroup hH (-(t / δ)) w))) t := by
    intro t
    have hd1 := (hasDerivAt_interaction hA hH w (t / δ)).scomp t ((hasDerivAt_id t).div_const δ)
    dsimp only [Function.comp_def] at hd1
    refine hd1.congr_deriv ?_
    have hcoe : (1 / δ : ℝ) • ((-I) • unitaryGroup hA (t / δ) ((H_op - A) (unitaryGroup hH (-(t / δ)) w))) =
        ((1 / δ : ℝ) : ℂ) • ((-I) • unitaryGroup hA (t / δ) ((H_op - A) (unitaryGroup hH (-(t / δ)) w))) := by
      rw [← Complex.coe_algebraMap, algebraMap_smul]
    rw [hcoe, smul_smul]
    congr 1; push_cast; ring
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (RCLike.re ⟪u, ((-I) / (δ : ℂ)) • unitaryGroup hA (t / δ) ((H_op - A) (unitaryGroup hH (-(t / δ)) w))⟫_ℂ) t := by
    intro t
    have h1 := ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hx_deriv t)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hx'_norm : ∀ t : ℝ,
      ‖((-I) / (δ : ℂ)) • unitaryGroup hA (t / δ) ((H_op - A) (unitaryGroup hH (-(t / δ)) w))‖ ≤ c := by
    intro t
    rw [norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ, unitaryGroup_isometry]
    calc 1 / δ * ‖(H_op - A) (unitaryGroup hH (-(t / δ)) w)‖
        ≤ 1 / δ * (‖H_op - A‖ * ‖unitaryGroup hH (-(t / δ)) w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ = 1 / δ * (‖H_op - A‖ * 1) := by rw [unitaryGroup_isometry, hw_norm]
      _ = c := by simp only [c]; ring
  have hφ_lip : LipschitzWith (Real.toNNReal c) φ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal c (le_of_lt hc0)]
    have hbd : ∀ t : ℝ, |deriv φ t| ≤ c := fun t => by
      rw [(hφ_deriv t).deriv]
      calc |RCLike.re ⟪u, _⟫_ℂ| ≤ ‖⟪u, _⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖u‖ * ‖((-I) / (δ : ℂ)) • unitaryGroup hA (t / δ) ((H_op - A) (unitaryGroup hH (-(t / δ)) w))‖ :=
          norm_inner_le_norm _ _
        _ = ‖((-I) / (δ : ℂ)) • unitaryGroup hA (t / δ) ((H_op - A) (unitaryGroup hH (-(t / δ)) w))‖ := by
          rw [hu_norm, one_mul]
        _ ≤ c := hx'_norm t
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · obtain ⟨z, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt
        (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt) (fun s _ => by rw [(hφ_deriv s).deriv]; exact hφ_deriv s)
      have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hdiff : φ t₂ - φ t₁ = deriv φ z * (t₂ - t₁) := by field_simp [hne] at hslope; linarith
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm t₂ t₁]
      exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)
    · simp
    · obtain ⟨z, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hgt
        (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt) (fun s _ => by rw [(hφ_deriv s).deriv]; exact hφ_deriv s)
      have hne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have hdiff : φ t₁ - φ t₂ = deriv φ z * (t₁ - t₂) := by field_simp [hne] at hslope; linarith
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)
  have hφ_bdd : ∀ t : ℝ, |φ t| ≤ 1 := fun t => by
    calc |RCLike.re ⟪u, xcurve t⟫_ℂ| ≤ ‖⟪u, xcurve t⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖xcurve t‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hu_norm, hx_unit t, mul_one]
  have hφ_speed : ∀ᵐ t ∂volume, φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1 := Filter.Eventually.of_forall fun t => by
    rw [(hφ_deriv t).deriv]
    exact spherical_bessel_ineq hu_norm (hx_unit t)
      (re_inner_eq_zero_of_const_norm hx_unit (hx_deriv t)) (hx'_norm t) hc0
  -- High-pass orthogonality: expand φ(t) as a finite sum of Re(z_{ij} exp(i (λ_i - μ_j)/δ * t))!
  have hφ_orth : ∫ t : ℝ, nu c t * φ t = 0 := by
    classical
    have hexpand : ∀ t : ℝ, φ t = ∑ i : Fin (Module.finrank ℂ H), ∑ j : Fin (Module.finrank ℂ H),
        if eigVal hA i ∈ E₁ ∧ eigVal hH j ∈ E₂ then
          ((starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hH j, w⟫_ℂ *
              ⟪eigBasis hA i, eigBasis hH j⟫_ℂ) *
            Complex.exp (I * (((eigVal hA i - eigVal hH j) / δ : ℝ) : ℂ) * (t : ℂ))).re
        else 0 := by
      intro t
      dsimp only [φ, xcurve]
      have hinner_exp : ⟪u, unitaryGroup hA (t / δ) (unitaryGroup hH (-(t / δ)) w)⟫_ℂ =
          ∑ i : Fin (Module.finrank ℂ H), ∑ j : Fin (Module.finrank ℂ H),
            if eigVal hA i ∈ E₁ ∧ eigVal hH j ∈ E₂ then
              (starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hH j, w⟫_ℂ *
                ⟪eigBasis hA i, eigBasis hH j⟫_ℂ) *
              Complex.exp (I * (((eigVal hA i - eigVal hH j) / δ : ℝ) : ℂ) * (t : ℂ))
            else 0 := by
        have h1 : ⟪u, unitaryGroup hA (t / δ) (unitaryGroup hH (-(t / δ)) w)⟫_ℂ =
            ⟪unitaryGroup hA (-(t / δ)) u, unitaryGroup hH (-(t / δ)) w⟫_ℂ := by
          rw [← unitaryGroup_adjoint hA (t / δ), ContinuousLinearMap.adjoint_inner_left]
        rw [h1]
        have hAu : unitaryGroup hA (-(t / δ)) u =
            ∑ i, if eigVal hA i ∈ E₁ then
              (Complex.exp (I * ((-(t / δ) : ℝ) : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, u⟫_ℂ) • eigBasis hA i
            else 0 := by
          rw [unitaryGroup_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hP1u, inner_eigBasis_spectralProj]
          split_ifs <;> simp
        have hHw : unitaryGroup hH (-(t / δ)) w =
            ∑ j, if eigVal hH j ∈ E₂ then
              (Complex.exp (I * ((-(t / δ) : ℝ) : ℂ) * (eigVal hH j : ℂ)) * ⟪eigBasis hH j, w⟫_ℂ) • eigBasis hH j
            else 0 := by
          rw [unitaryGroup_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← hP2w, inner_eigBasis_spectralProj]
          split_ifs <;> simp
        rw [hAu, hHw, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : eigVal hA i ∈ E₁ <;> by_cases hj : eigVal hH j ∈ E₂
        · simp only [hi, hj, and_self, ↓reduceIte]
          rw [inner_smul_left, inner_smul_right (y := eigBasis hH j), map_mul, ← Complex.exp_conj]
          have hconj : starRingEnd ℂ (I * ((-(t / δ) : ℝ) : ℂ) * (eigVal hA i : ℂ)) =
              I * ((t / δ : ℝ) : ℂ) * (eigVal hA i : ℂ) := by
            apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
          rw [hconj]
          have hexp_mul : Complex.exp (I * ((t / δ : ℝ) : ℂ) * (eigVal hA i : ℂ)) *
              Complex.exp (I * ((-(t / δ) : ℝ) : ℂ) * (eigVal hH j : ℂ)) =
              Complex.exp (I * (((eigVal hA i - eigVal hH j) / δ : ℝ) : ℂ) * (t : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [← hexp_mul]; ring
        · simp [hi, hj]
        · simp [hi, hj]
        · simp [hi, hj]
      change (⟪u, unitaryGroup hA (t / δ) (unitaryGroup hH (-(t / δ)) w)⟫_ℂ).re = _
      rw [hinner_exp, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp_rw [hexpand, Finset.mul_sum]
    have hint_term : ∀ i j, Integrable (fun t : ℝ => nu c t *
        if eigVal hA i ∈ E₁ ∧ eigVal hH j ∈ E₂ then
          ((starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hH j, w⟫_ℂ *
              ⟪eigBasis hA i, eigBasis hH j⟫_ℂ) *
            Complex.exp (I * (((eigVal hA i - eigVal hH j) / δ : ℝ) : ℂ) * (t : ℂ))).re
        else 0) volume := by
      intro i j
      by_cases h : eigVal hA i ∈ E₁ ∧ eigVal hH j ∈ E₂
      · simp only [h, ↓reduceIte]
        set z : ℂ := starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hH j, w⟫_ℂ * ⟪eigBasis hA i, eigBasis hH j⟫_ℂ
        refine ((integrable_nu hc0 hc1).norm.const_mul ‖z‖).mono'
          ((continuous_nu hc0 hc1).mul (Complex.continuous_re.comp
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))))).aestronglyMeasurable ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hre_le : |(z * Complex.exp (I * (((eigVal hA i - eigVal hH j) / δ : ℝ) : ℂ) * (t : ℂ))).re| ≤ ‖z‖ := by
          calc |(z * _).re| ≤ ‖z * _‖ := Complex.abs_re_le_norm _
            _ = ‖z‖ * ‖Complex.exp (I * (((eigVal hA i - eigVal hH j) / δ : ℝ) : ℂ) * (t : ℂ))‖ := norm_mul _ _
            _ = ‖z‖ := by rw [Complex.norm_exp]; simp [Complex.mul_re]
        calc |nu c t| * |(z * _).re| ≤ |nu c t| * ‖z‖ := mul_le_mul_of_nonneg_left hre_le (abs_nonneg _)
          _ = ‖z‖ * |nu c t| := mul_comm _ _
      · simp only [h, ↓reduceIte, mul_zero]; exact integrable_zero _ _ _
    rw [integral_finset_sum' _ _ (fun i _ => integrable_finset_sum' _ _ (fun j _ => hint_term i j))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finset_sum' _ _ (fun j _ => hint_term i j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : eigVal hA i ∈ E₁ ∧ eigVal hH j ∈ E₂
    · simp only [h, ↓reduceIte]
      have hω : 1 ≤ |(eigVal hA i - eigVal hH j) / δ| := by
        rw [abs_div, abs_of_pos hδ, one_le_div hδ]
        exact hsep _ h.1 _ h.2
      exact integral_nu_mul_cexp_re_eq_zero hc0 hc1 hω _
    · simp [h]
  -- Conclude via Theorem 1!
  have hthm1 := nonlinear_bohr_favard_zero hc0 hc1 hφ_lip hφ_bdd hφ_speed hφ_orth
  have hφ0 : φ 0 = r₁ / r₂ := by
    dsimp only [φ, xcurve]
    simp only [zero_div, neg_zero, unitaryGroup_zero]
    exact hre_uw
  rw [hφ0] at hthm1
  have hr2_le : r₂ ≤ ‖v‖ := hP₂.norm_le_one v
  have hsin_eq : Real.sin (π * c / 2) = Real.sin (π / 2 * c) := by ring_nf
  rw [hsin_eq] at hthm1
  calc ‖(P₁ * P₂) v‖ = r₁ := rfl
    _ = r₂ * (r₁ / r₂) := by field_simp [ne_of_gt hr₂]
    _ ≤ r₂ * Real.sin (π / 2 * c) := mul_le_mul_of_nonneg_left hthm1 (le_of_lt hr₂)
    _ ≤ ‖v‖ * Real.sin (π / 2 * c) := mul_le_mul_of_nonneg_right hr2_le hsin_nn
    _ = Real.sin (π / 2 * c) * ‖v‖ := mul_comm _ _

/-! ### Section 5: Theorem 3 — Sharp Nonlinear Generic `sin 2Θ` Theorem -/

/-- **Theorem 3 (Sharp Nonlinear Generic `sin 2Θ` Theorem)**:
Let `A, V` be self-adjoint on `H`, `P = E_A(σ)` with `dist(σ, σᶜ ∩ σ(A)) ≥ d > 0`
(expressed as `∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j|`),
`‖V‖ ≤ d / 2`, and `Q` be ANY orthogonal projection commuting with `H_op = A + V`.
Then `2 * ‖P * Q * (1 - P)‖ ≤ sin(π * (‖V‖ / d))`. -/
theorem sharp_nonlinear_sin2theta {A V Q : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j|)
    (hV_le : ‖V‖ ≤ d / 2)
    (hQ : IsOrthoProj Q) (hcomm : Q * (A + V) = (A + V) * Q) :
    2 * ‖spectralProj hA σ * Q * (1 - spectralProj hA σ)‖ ≤ Real.sin (π * (‖V‖ / d)) := by
  set P := spectralProj hA σ
  have hP : IsOrthoProj P := spectralProj_isOrthoProj hA σ
  set H_op := A + V
  have hH : IsSelfAdjointCLM H_op := hA.add hV
  set R : H →L[ℂ] H := 1 - (2 : ℂ) • Q
  have hR_comm : R * H_op = H_op * R := by
    simp only [R, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hcomm]
  have hR_sq : R * R = 1 := by
    simp only [R, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_smul, hQ.idem]
    module
  have hR_sa : ContinuousLinearMap.adjoint R = R := by
    dsimp only [R]
    rw [map_sub, ContinuousLinearMap.adjoint_one, map_smulₛₗ, Complex.conj_ofNat, hQ.selfAdj]
  have hR_iso : ∀ x : H, ‖R x‖ = ‖x‖ := fun x => by
    have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ⟪R x, R x⟫_ℂ = ⟪x, x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right R x (R x), hR_sa]
        change ⟪x, (R * R) x⟫_ℂ = ⟪x, x⟫_ℂ; rw [hR_sq]; rfl
      have h2 := congrArg Complex.re h1
      rw [re_inner_self_eq_norm_sq, re_inner_self_eq_norm_sq] at h2
      exact h2
    nlinarith [norm_nonneg (R x), norm_nonneg x]
  -- Boundary cases ‖V‖ = 0 and ‖V‖ = d / 2
  by_cases hV0 : ‖V‖ = 0
  · have hVeq : V = 0 := norm_eq_zero.mp hV0
    rw [hV0, zero_div, mul_zero, Real.sin_zero]
    have hQA : Q * A = A * Q := by simpa [H_op, hVeq] using hcomm
    -- Since Q commutes with A, Q preserves eigenspaces so P * Q * (1 - P) = 0
    have hPQ0 : P * Q * (1 - P) = 0 := by
      ext v
      apply ext_inner_left ℂ
      intro u
      change ⟪u, (P * Q * (1 - P)) v⟫_ℂ = ⟪u, (0 : H)⟫_ℂ
      rw [inner_zero_right]
      have h1 : ⟪u, (P * Q * (1 - P)) v⟫_ℂ = ⟪P u, Q ((1 - P) v)⟫_ℂ := by
        change ⟪u, P (Q ((1 - P) v))⟫_ℂ = _
        have hadj := ContinuousLinearMap.adjoint_inner_right P u (Q ((1 - P) v))
        rw [hP.selfAdj] at hadj
        exact hadj
      rw [h1, ← spectralProj_compl hA σ]
      classical
      rw [spectralProj_apply, spectralProj_apply, sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_sum, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hi hj
      · rw [map_smul, inner_smul_left, inner_smul_right]
        have hne : (eigVal hA i : ℂ) ≠ (eigVal hA j : ℂ) := by
          intro heq
          have hreal : eigVal hA i = eigVal hA j := Complex.ofReal_injective heq
          have hdist := hgap i j hi hj
          rw [hreal, sub_self, abs_zero] at hdist; linarith
        have horth : ⟪eigBasis hA i, Q (eigBasis hA j)⟫_ℂ = 0 := by
          have hstep1 : (eigVal hA i : ℂ) * ⟪eigBasis hA i, Q (eigBasis hA j)⟫_ℂ =
              ⟪A (eigBasis hA i), Q (eigBasis hA j)⟫_ℂ := by
            rw [apply_eigBasis hA i, inner_smul_left, Complex.conj_ofReal]
          have hstep2 : ⟪A (eigBasis hA i), Q (eigBasis hA j)⟫_ℂ =
              (eigVal hA j : ℂ) * ⟪eigBasis hA i, Q (eigBasis hA j)⟫_ℂ := by
            rw [← hA.inner_right, show A (Q (eigBasis hA j)) = Q (A (eigBasis hA j)) by
              change (A * Q) _ = (Q * A) _; rw [hQA], apply_eigBasis hA j, map_smul, inner_smul_right]
          have hdiff : ((eigVal hA i : ℂ) - (eigVal hA j : ℂ)) * ⟪eigBasis hA i, Q (eigBasis hA j)⟫_ℂ = 0 := by
            linear_combination hstep1 + hstep2
          exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
        rw [horth, mul_zero, mul_zero]
      · simp
      · simp
      · simp
    rw [hPQ0, norm_zero, mul_zero]
  by_cases hV1 : ‖V‖ = d / 2
  · have hpi : π * (‖V‖ / d) = π / 2 := by rw [hV1]; field_simp [ne_of_gt hd]
    rw [hpi, Real.sin_pi_div_two]
    -- Using sin_two_theta_algebra: 4 ‖X‖^2 = 4 ‖T - T^2‖ ≤ 1
    -- Even simpler: 2 * P * Q * (1 - P) = - P * R * (1 - P), and ‖P * R * (1 - P)‖ ≤ 1!
    have hPR : (2 : ℂ) • (P * Q * (1 - P)) = -(P * R * (1 - P)) := by
      have hP1P : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.idem, sub_self]
      have h1 : P * R * (1 - P) = P * (1 - P) - (2 : ℂ) • (P * Q * (1 - P)) := by
        simp only [R, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
          smul_sub, mul_assoc]
        module
      rw [h1, hP1P, zero_sub, neg_neg]
    have hnorm_eq : 2 * ‖P * Q * (1 - P)‖ = ‖P * R * (1 - P)‖ := by
      have h1 := congrArg norm hPR
      rw [norm_smul, Complex.norm_ofNat, norm_neg] at h1; exact h1
    rw [hnorm_eq]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖P (R ((1 - P) x))‖ ≤ 1 * ‖x‖
    rw [one_mul]
    calc ‖P (R ((1 - P) x))‖ ≤ ‖R ((1 - P) x)‖ := hP.norm_le_one _
      _ = ‖(1 - P) x‖ := hR_iso _
      _ ≤ ‖x‖ := hP.one_sub.norm_le_one _
  -- Main case: c = 2 * ‖V‖ / d ∈ (0, 1)!
  set c : ℝ := 2 * ‖V‖ / d
  have hc0 : 0 < c := by
    have hVp : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hV0)
    positivity
  have hc1 : c < 1 := by
    have hVlt : ‖V‖ < d / 2 := lt_of_le_of_ne hV_le hV1
    rw [div_lt_one hd]; linarith
  have hsin_nn : 0 ≤ Real.sin (π * c / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  -- Note 2 * P * Q * (1 - P) = - P * R * (1 - P)
  have hPR : (2 : ℂ) • (P * Q * (1 - P)) = -(P * R * (1 - P)) := by
    have hP1P : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP.idem, sub_self]
    have h1 : P * R * (1 - P) = P * (1 - P) - (2 : ℂ) • (P * Q * (1 - P)) := by
      simp only [R, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_sub, mul_assoc]
      module
    rw [h1, hP1P, zero_sub, neg_neg]
  have hnorm_eq : 2 * ‖P * Q * (1 - P)‖ = ‖P * R * (1 - P)‖ := by
    have h1 := congrArg norm hPR
    rw [norm_smul, Complex.norm_ofNat, norm_neg] at h1; exact h1
  have hsin_eq : Real.sin (π * (‖V‖ / d)) = Real.sin (π * c / 2) := by
    congr 1; simp only [c]; ring
  rw [hnorm_eq, hsin_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ hsin_nn
  intro v
  by_cases hv : (P * R * (1 - P)) v = 0
  · rw [hv, norm_zero]; exact mul_nonneg hsin_nn (norm_nonneg v)
  have h1Pv_ne : (1 - P) v ≠ 0 := by
    intro h0; apply hv; change P (R ((1 - P) v)) = 0; rw [h0, map_zero, map_zero]
  set r₁ : ℝ := ‖(P * R * (1 - P)) v‖
  set r₂ : ℝ := ‖(1 - P) v‖
  have hr₁ : 0 < r₁ := norm_pos_iff.mpr hv
  have hr₂ : 0 < r₂ := norm_pos_iff.mpr h1Pv_ne
  set u : H := (r₁⁻¹ : ℂ) • (P * R * (1 - P)) v
  set w : H := (r₂⁻¹ : ℂ) • (1 - P) v
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁]
    exact inv_mul_cancel₀ (ne_of_gt hr₁)
  have hw_norm : ‖w‖ = 1 := by
    simp only [w, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₂]
    exact inv_mul_cancel₀ (ne_of_gt hr₂)
  have hPu : P u = u := by
    simp only [u, map_smul]; congr 1
    change (P * P * R * (1 - P)) v = (P * R * (1 - P)) v; rw [hP.idem]
  have h1Pw : (1 - P) w = w := by
    simp only [w, map_smul]; congr 1
    change ((1 - P) * (1 - P)) v = (1 - P) v; rw [hP.one_sub.idem]
  have hre_uRw : RCLike.re ⟪u, R w⟫_ℂ = r₁ / r₂ := by
    have h1 : ⟪(P * R * (1 - P)) v, R ((1 - P) v)⟫_ℂ = ((r₁ ^ 2 : ℝ) : ℂ) := by
      calc ⟪P (R ((1 - P) v)), R ((1 - P) v)⟫_ℂ = ⟪P (P (R ((1 - P) v))), R ((1 - P) v)⟫_ℂ := by
            change ⟪P (R ((1 - P) v)), _⟫_ℂ = ⟪(P * P) (R ((1 - P) v)), _⟫_ℂ; rw [hP.idem]
        _ = ⟪P (R ((1 - P) v)), (ContinuousLinearMap.adjoint P) (R ((1 - P) v))⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right P _ _).symm
        _ = ⟪(P * R * (1 - P)) v, (P * R * (1 - P)) v⟫_ℂ := by rw [hP.selfAdj]; rfl
        _ = (r₁ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
        _ = ((r₁ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ 2).symm
    simp only [u, w, map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, h1]
    have hre_calc : RCLike.re ((r₂⁻¹ : ℂ) * ((r₁⁻¹ : ℂ) * ((r₁ ^ 2 : ℝ) : ℂ))) = r₂⁻¹ * (r₁⁻¹ * r₁ ^ 2) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; rfl
    rw [hre_calc]
    field_simp [ne_of_gt hr₁, ne_of_gt hr₂]
  -- Define unitary reflection flow y(t) = U_A(t/d) R U_A(-t/d) w = W(t/d) R W(t/d)^* w!
  let ycurve : ℝ → H := fun t => unitaryGroup hA (t / d) (R (unitaryGroup hA (-(t / d)) w))
  let φ : ℝ → ℝ := fun t => RCLike.re ⟪u, ycurve t⟫_ℂ
  have hy_unit : ∀ t : ℝ, ‖ycurve t‖ = 1 := fun t => by
    dsimp only [ycurve]
    rw [unitaryGroup_isometry, hR_iso, unitaryGroup_isometry, hw_norm]
  -- Compute HasDerivAt of ycurve directly via U_A(s) R U_A(-s) w using [H, R] = 0!
  have hy_deriv : ∀ t : ℝ, HasDerivAt ycurve
      (((-I) / (d : ℂ)) • unitaryGroup hA (t / d) ((V * R - R * V) (unitaryGroup hA (-(t / d)) w))) t := by
    intro t
    have hcomm_AV : A * R - R * A = -(V * R - R * V) := by
      have h1 : (A + V) * R = R * (A + V) := hR_comm.symm
      rw [add_mul, mul_add] at h1
      calc A * R - R * A = (A * R + V * R) - R * A - V * R := by abel
        _ = (R * A + R * V) - R * A - V * R := by rw [h1]
        _ = -(V * R - R * V) := by abel
    have hds : ∀ s : ℝ, HasDerivAt (fun r : ℝ => unitaryGroup hA r (R (unitaryGroup hA (-r) w)))
        ((-I) • unitaryGroup hA s ((V * R - R * V) (unitaryGroup hA (-s) w))) s := by
      intro s
      have hfun : (fun r : ℝ => unitaryGroup hA r (R (unitaryGroup hA (-r) w))) =
          fun r : ℝ => ∑ i, (Complex.exp (I * (r : ℂ) * (eigVal hA i : ℂ)) *
            ⟪eigBasis hA i, R (unitaryGroup hA (-r) w)⟫_ℂ) • eigBasis hA i := rfl
      rw [hfun]
      have hUA_neg : HasDerivAt (fun r : ℝ => unitaryGroup hA (-r) w)
          ((-I) • A (unitaryGroup hA (-s) w)) s := by
        have h1 := (unitaryGroup_hasDerivAt hA w (-s)).scomp s (hasDerivAt_neg s)
        dsimp only [Function.comp_def] at h1
        exact h1.congr_deriv (by simp [neg_smul])
      have hterm : ∀ i : Fin (Module.finrank ℂ H),
          HasDerivAt (fun r : ℝ => (Complex.exp (I * (r : ℂ) * (eigVal hA i : ℂ)) *
            ⟪eigBasis hA i, R (unitaryGroup hA (-r) w)⟫_ℂ) • eigBasis hA i)
            (((-I) * (Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ)) *
              ⟪eigBasis hA i, (V * R - R * V) (unitaryGroup hA (-s) w)⟫_ℂ)) • eigBasis hA i) s := by
        intro i
        have he1 : HasDerivAt (fun r : ℝ => Complex.exp (I * (r : ℂ) * (eigVal hA i : ℂ)))
            (I * (eigVal hA i : ℂ) * Complex.exp (I * (s : ℂ) * (eigVal hA i : ℂ))) s := by
          have hlin : HasDerivAt (fun w : ℂ => I * w * (eigVal hA i : ℂ)) (I * (eigVal hA i : ℂ)) (s : ℂ) := by
            simpa [mul_assoc, mul_comm, mul_left_comm] using
              ((hasDerivAt_id (s : ℂ)).const_mul I).mul_const (eigVal hA i : ℂ)
          exact (((Complex.hasDerivAt_exp _).comp (s : ℂ) hlin).comp_ofReal).congr_deriv (by ring)
        have hR_deriv : HasDerivAt (fun r : ℝ => R (unitaryGroup hA (-r) w))
            ((-I) • R (A (unitaryGroup hA (-s) w))) s := by
          have h1 := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hUA_neg
          dsimp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] at h1
          simpa [map_smul] using h1
        have hinner : HasDerivAt (fun r : ℝ => ⟪eigBasis hA i, R (unitaryGroup hA (-r) w)⟫_ℂ)
            ((-I) * ⟪eigBasis hA i, R (A (unitaryGroup hA (-s) w))⟫_ℂ) s := by
          have h1 := ((innerSL ℂ (eigBasis hA i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hR_deriv
          dsimp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply] at h1
          simpa [inner_smul_right] using h1
        have hprod := (he1.mul hinner).smul_const (eigBasis hA i)
        refine hprod.congr_deriv ?_
        congr 1
        have hcomm_inner : ⟪eigBasis hA i, (V * R - R * V) (unitaryGroup hA (-s) w)⟫_ℂ =
            ⟪eigBasis hA i, R (A (unitaryGroup hA (-s) w))⟫_ℂ -
              (eigVal hA i : ℂ) * ⟪eigBasis hA i, R (unitaryGroup hA (-s) w)⟫_ℂ := by
          have h1 : (V * R - R * V) = R * A - A * R := by rw [← neg_neg (V * R - R * V), ← hcomm_AV]; abel
          rw [h1]
          change ⟪eigBasis hA i, R (A (unitaryGroup hA (-s) w)) - A (R (unitaryGroup hA (-s) w))⟫_ℂ = _
          rw [inner_sub_right, hA.inner_right, apply_eigBasis hA i, inner_smul_left, Complex.conj_ofReal]
        rw [hcomm_inner]; ring
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
      refine hsum.congr_deriv ?_
      conv_rhs => rw [unitaryGroup_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    have hd1 := (hds (t / d)).scomp t ((hasDerivAt_id t).div_const d)
    dsimp only [Function.comp_def] at hd1
    refine hd1.congr_deriv ?_
    have hcoe : (1 / d : ℝ) • ((-I) • unitaryGroup hA (t / d) ((V * R - R * V) (unitaryGroup hA (-(t / d)) w))) =
        ((1 / d : ℝ) : ℂ) • ((-I) • unitaryGroup hA (t / d) ((V * R - R * V) (unitaryGroup hA (-(t / d)) w))) := by
      rw [← Complex.coe_algebraMap, algebraMap_smul]
    rw [hcoe, smul_smul]
    congr 1; push_cast; ring
  have hy'_norm : ∀ t : ℝ,
      ‖((-I) / (d : ℂ)) • unitaryGroup hA (t / d) ((V * R - R * V) (unitaryGroup hA (-(t / d)) w))‖ ≤ c := by
    intro t
    rw [norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd, unitaryGroup_isometry]
    have hcomm_bd : ‖(V * R - R * V) (unitaryGroup hA (-(t / d)) w)‖ ≤ 2 * ‖V‖ := by
      change ‖V (R (unitaryGroup hA (-(t / d)) w)) - R (V (unitaryGroup hA (-(t / d)) w))‖ ≤ 2 * ‖V‖
      have h1 : ‖V (R (unitaryGroup hA (-(t / d)) w))‖ ≤ ‖V‖ := by
        calc ‖V (R (unitaryGroup hA (-(t / d)) w))‖
            ≤ ‖V‖ * ‖R (unitaryGroup hA (-(t / d)) w)‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖V‖ := by rw [hR_iso, unitaryGroup_isometry, hw_norm, mul_one]
      have h2 : ‖R (V (unitaryGroup hA (-(t / d)) w))‖ ≤ ‖V‖ := by
        rw [hR_iso]
        calc ‖V (unitaryGroup hA (-(t / d)) w)‖
            ≤ ‖V‖ * ‖unitaryGroup hA (-(t / d)) w‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖V‖ := by rw [unitaryGroup_isometry, hw_norm, mul_one]
      linarith [norm_sub_le (V (R (unitaryGroup hA (-(t / d)) w))) (R (V (unitaryGroup hA (-(t / d)) w)))]
    calc 1 / d * ‖(V * R - R * V) (unitaryGroup hA (-(t / d)) w)‖
        ≤ 1 / d * (2 * ‖V‖) := mul_le_mul_of_nonneg_left hcomm_bd (by positivity)
      _ = c := by simp only [c]; ring
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (RCLike.re ⟪u, ((-I) / (d : ℂ)) • unitaryGroup hA (t / d) ((V * R - R * V) (unitaryGroup hA (-(t / d)) w))⟫_ℂ) t :=
    fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hy_deriv t))
  have hφ_lip : LipschitzWith (Real.toNNReal c) φ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal c (le_of_lt hc0)]
    have hbd : ∀ t : ℝ, |deriv φ t| ≤ c := fun t => by
      rw [(hφ_deriv t).deriv]
      calc |RCLike.re ⟪u, _⟫_ℂ| ≤ ‖⟪u, _⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖u‖ * ‖((-I) / (d : ℂ)) • unitaryGroup hA (t / d) ((V * R - R * V) (unitaryGroup hA (-(t / d)) w))‖ :=
          norm_inner_le_norm _ _
        _ = ‖((-I) / (d : ℂ)) • unitaryGroup hA (t / d) ((V * R - R * V) (unitaryGroup hA (-(t / d)) w))‖ := by
          rw [hu_norm, one_mul]
        _ ≤ c := hy'_norm t
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · obtain ⟨z, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt
        (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt) (fun s _ => by rw [(hφ_deriv s).deriv]; exact hφ_deriv s)
      have hne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      have hdiff : φ t₂ - φ t₁ = deriv φ z * (t₂ - t₁) := by field_simp [hne] at hslope; linarith
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm t₂ t₁]
      exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)
    · simp
    · obtain ⟨z, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hgt
        (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt) (fun s _ => by rw [(hφ_deriv s).deriv]; exact hφ_deriv s)
      have hne : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      have hdiff : φ t₁ - φ t₂ = deriv φ z * (t₁ - t₂) := by field_simp [hne] at hslope; linarith
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)
  have hφ_bdd : ∀ t : ℝ, |φ t| ≤ 1 := fun t => by
    calc |RCLike.re ⟪u, ycurve t⟫_ℂ| ≤ ‖⟪u, ycurve t⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖u‖ * ‖ycurve t‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hu_norm, hy_unit t, mul_one]
  have hφ_speed : ∀ᵐ t ∂volume, φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1 := Filter.Eventually.of_forall fun t => by
    rw [(hφ_deriv t).deriv]
    exact spherical_bessel_ineq hu_norm (hy_unit t)
      (re_inner_eq_zero_of_const_norm hy_unit (hy_deriv t)) (hy'_norm t) hc0
  -- High-pass orthogonality: frequencies are (λ_i - λ_j)/d with λ_i ∈ σ, λ_j ∉ σ, so |ω| ≥ 1!
  have hφ_orth : ∫ t : ℝ, nu c t * φ t = 0 := by
    classical
    have hexpand : ∀ t : ℝ, φ t = ∑ i : Fin (Module.finrank ℂ H), ∑ j : Fin (Module.finrank ℂ H),
        if eigVal hA i ∈ σ ∧ eigVal hA j ∉ σ then
          ((starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hA j, w⟫_ℂ *
              ⟪eigBasis hA i, R (eigBasis hA j)⟫_ℂ) *
            Complex.exp (I * (((eigVal hA i - eigVal hA j) / d : ℝ) : ℂ) * (t : ℂ))).re
        else 0 := by
      intro t
      dsimp only [φ, ycurve]
      have hinner_exp : ⟪u, unitaryGroup hA (t / d) (R (unitaryGroup hA (-(t / d)) w))⟫_ℂ =
          ∑ i : Fin (Module.finrank ℂ H), ∑ j : Fin (Module.finrank ℂ H),
            if eigVal hA i ∈ σ ∧ eigVal hA j ∉ σ then
              (starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hA j, w⟫_ℂ *
                ⟪eigBasis hA i, R (eigBasis hA j)⟫_ℂ) *
              Complex.exp (I * (((eigVal hA i - eigVal hA j) / d : ℝ) : ℂ) * (t : ℂ))
            else 0 := by
        have h1 : ⟪u, unitaryGroup hA (t / d) (R (unitaryGroup hA (-(t / d)) w))⟫_ℂ =
            ⟪unitaryGroup hA (-(t / d)) u, R (unitaryGroup hA (-(t / d)) w)⟫_ℂ := by
          rw [← unitaryGroup_adjoint hA (t / d), ContinuousLinearMap.adjoint_inner_left]
        rw [h1]
        have hAu : unitaryGroup hA (-(t / d)) u =
            ∑ i, if eigVal hA i ∈ σ then
              (Complex.exp (I * ((-(t / d) : ℝ) : ℂ) * (eigVal hA i : ℂ)) * ⟪eigBasis hA i, u⟫_ℂ) • eigBasis hA i
            else 0 := by
          rw [unitaryGroup_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hPu, inner_eigBasis_spectralProj]
          split_ifs <;> simp
        have hAw : unitaryGroup hA (-(t / d)) w =
            ∑ j, if eigVal hA j ∉ σ then
              (Complex.exp (I * ((-(t / d) : ℝ) : ℂ) * (eigVal hA j : ℂ)) * ⟪eigBasis hA j, w⟫_ℂ) • eigBasis hA j
            else 0 := by
          rw [unitaryGroup_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcw : spectralProj hA σᶜ w = w := by rw [spectralProj_compl]; exact h1Pw
          rw [← hcw, inner_eigBasis_spectralProj]
          by_cases hj : eigVal hA j ∈ σ <;> simp [Set.mem_compl_iff, hj]
        rw [hAu, hAw, map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : eigVal hA i ∈ σ <;> by_cases hj : eigVal hA j ∈ σ
        · simp [hi, hj]
        · simp only [hi, hj, not_false_eq_true, and_self, ↓reduceIte]
          rw [map_smul, inner_smul_left, inner_smul_right (y := R (eigBasis hA j)), map_mul, ← Complex.exp_conj]
          have hconj : starRingEnd ℂ (I * ((-(t / d) : ℝ) : ℂ) * (eigVal hA i : ℂ)) =
              I * ((t / d : ℝ) : ℂ) * (eigVal hA i : ℂ) := by
            apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
          rw [hconj]
          have hexp_mul : Complex.exp (I * ((t / d : ℝ) : ℂ) * (eigVal hA i : ℂ)) *
              Complex.exp (I * ((-(t / d) : ℝ) : ℂ) * (eigVal hA j : ℂ)) =
              Complex.exp (I * (((eigVal hA i - eigVal hA j) / d : ℝ) : ℂ) * (t : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [← hexp_mul]; ring
        · simp [hi, hj]
        · simp [hi, hj]
      change (⟪u, unitaryGroup hA (t / d) (R (unitaryGroup hA (-(t / d)) w))⟫_ℂ).re = _
      rw [hinner_exp, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp_rw [hexpand, Finset.mul_sum]
    have hint_term : ∀ i j, Integrable (fun t : ℝ => nu c t *
        if eigVal hA i ∈ σ ∧ eigVal hA j ∉ σ then
          ((starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hA j, w⟫_ℂ *
              ⟪eigBasis hA i, R (eigBasis hA j)⟫_ℂ) *
            Complex.exp (I * (((eigVal hA i - eigVal hA j) / d : ℝ) : ℂ) * (t : ℂ))).re
        else 0) volume := by
      intro i j
      by_cases h : eigVal hA i ∈ σ ∧ eigVal hA j ∉ σ
      · simp only [h, ↓reduceIte]
        set z : ℂ := starRingEnd ℂ ⟪eigBasis hA i, u⟫_ℂ * ⟪eigBasis hA j, w⟫_ℂ *
          ⟪eigBasis hA i, R (eigBasis hA j)⟫_ℂ
        refine ((integrable_nu hc0 hc1).norm.const_mul ‖z‖).mono'
          ((continuous_nu hc0 hc1).mul (Complex.continuous_re.comp
            (continuous_const.mul (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))))).aestronglyMeasurable ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        have hre_le : |(z * Complex.exp (I * (((eigVal hA i - eigVal hA j) / d : ℝ) : ℂ) * (t : ℂ))).re| ≤ ‖z‖ := by
          calc |(z * _).re| ≤ ‖z * _‖ := Complex.abs_re_le_norm _
            _ = ‖z‖ * ‖Complex.exp (I * (((eigVal hA i - eigVal hA j) / d : ℝ) : ℂ) * (t : ℂ))‖ := norm_mul _ _
            _ = ‖z‖ := by rw [Complex.norm_exp]; simp [Complex.mul_re]
        calc |nu c t| * |(z * _).re| ≤ |nu c t| * ‖z‖ := mul_le_mul_of_nonneg_left hre_le (abs_nonneg _)
          _ = ‖z‖ * |nu c t| := mul_comm _ _
      · simp only [h, ↓reduceIte, mul_zero]; exact integrable_zero _ _ _
    rw [integral_finset_sum' _ _ (fun i _ => integrable_finset_sum' _ _ (fun j _ => hint_term i j))]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finset_sum' _ _ (fun j _ => hint_term i j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : eigVal hA i ∈ σ ∧ eigVal hA j ∉ σ
    · simp only [h, ↓reduceIte]
      have hω : 1 ≤ |(eigVal hA i - eigVal hA j) / d| := by
        rw [abs_div, abs_of_pos hd, one_le_div hd]
        exact hgap i j h.1 h.2
      exact integral_nu_mul_cexp_re_eq_zero hc0 hc1 hω _
    · simp [h]
  -- Conclude via Theorem 1!
  have hthm1 := nonlinear_bohr_favard_zero hc0 hc1 hφ_lip hφ_bdd hφ_speed hφ_orth
  have hφ0 : φ 0 = r₁ / r₂ := by
    dsimp only [φ, ycurve]
    simp only [zero_div, neg_zero, unitaryGroup_zero]
    exact hre_uRw
  rw [hφ0] at hthm1
  have hr2_le : r₂ ≤ ‖v‖ := hP.one_sub.norm_le_one v
  calc ‖(P * R * (1 - P)) v‖ = r₁ := rfl
    _ = r₂ * (r₁ / r₂) := by field_simp [ne_of_gt hr₂]
    _ ≤ r₂ * Real.sin (π * c / 2) := mul_le_mul_of_nonneg_left hthm1 (le_of_lt hr₂)
    _ ≤ ‖v‖ * Real.sin (π * c / 2) := mul_le_mul_of_nonneg_right hr2_le hsin_nn
    _ = Real.sin (π * c / 2) * ‖v‖ := mul_comm _ _

/-! ### Section 6: Spectral localization, operator norm lemmas, and Theorem 4 (`SP-01`) -/

/-- Open `r`-neighborhood of a set `S ⊆ ℝ`: `{x | ∃ s ∈ S, |x - s| < r}`. -/
def openNbhd (S : Set ℝ) (r : ℝ) : Set ℝ := {x : ℝ | ∃ s ∈ S, |x - s| < r}

/-- C*-norm identity `‖X * X†‖ = ‖X‖^2` on a finite-dimensional complex Hilbert space. -/
lemma norm_mul_adjoint_self (X : H →L[ℂ] H) :
    ‖X * ContinuousLinearMap.adjoint X‖ = ‖X‖ ^ 2 := by
  have hadj_norm : ‖ContinuousLinearMap.adjoint X‖ = ‖X‖ :=
    ContinuousLinearMap.adjoint.norm_map X
  apply le_antisymm
  · calc ‖X * ContinuousLinearMap.adjoint X‖
        ≤ ‖X‖ * ‖ContinuousLinearMap.adjoint X‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖X‖ ^ 2 := by rw [hadj_norm, sq]
  · have hle : ∀ x : H, ‖ContinuousLinearMap.adjoint X x‖ ^ 2 ≤
        ‖X * ContinuousLinearMap.adjoint X‖ * ‖x‖ ^ 2 := by
      intro x
      have h1 : ‖ContinuousLinearMap.adjoint X x‖ ^ 2 =
          RCLike.re ⟪x, (X * ContinuousLinearMap.adjoint X) x⟫_ℂ := by
        have h2 : ⟪ContinuousLinearMap.adjoint X x, ContinuousLinearMap.adjoint X x⟫_ℂ =
            ⟪x, X (ContinuousLinearMap.adjoint X x)⟫_ℂ := by
          have hadj := ContinuousLinearMap.adjoint_inner_right (ContinuousLinearMap.adjoint X) x
            (ContinuousLinearMap.adjoint X x)
          rw [ContinuousLinearMap.adjoint_adjoint] at hadj
          exact hadj.symm
        have h3 := congrArg Complex.re h2
        rw [re_inner_self_eq_norm_sq] at h3
        exact h3
      rw [h1]
      calc RCLike.re ⟪x, (X * ContinuousLinearMap.adjoint X) x⟫_ℂ
          ≤ ‖⟪x, (X * ContinuousLinearMap.adjoint X) x⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖(X * ContinuousLinearMap.adjoint X) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖X * ContinuousLinearMap.adjoint X‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖X * ContinuousLinearMap.adjoint X‖ * ‖x‖ ^ 2 := by ring
    have hsqrt : ‖ContinuousLinearMap.adjoint X‖ ≤ Real.sqrt ‖X * ContinuousLinearMap.adjoint X‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      have hsq : ‖ContinuousLinearMap.adjoint X x‖ ^ 2 ≤
          (Real.sqrt ‖X * ContinuousLinearMap.adjoint X‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; exact hle x
      nlinarith [norm_nonneg (ContinuousLinearMap.adjoint X x),
        mul_nonneg (Real.sqrt_nonneg ‖X * ContinuousLinearMap.adjoint X‖) (norm_nonneg x)]
    rw [hadj_norm] at hsqrt
    have hsq := sq_le_sq' (by linarith [norm_nonneg X, Real.sqrt_nonneg ‖X * ContinuousLinearMap.adjoint X‖]) hsqrt
    rwa [Real.sq_sqrt (norm_nonneg _)] at hsq

/-- Operator norm bound for a self-adjoint operator from a uniform bound on its eigenvalues. -/
lemma norm_le_of_eigVal_le {T : H →L[ℂ] H} (hT : IsSelfAdjointCLM T) {M : ℝ} (hM : 0 ≤ M)
    (heig : ∀ i, |eigVal hT i| ≤ M) : ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have hsq : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [← (eigBasis hT).sum_sq_norm_inner_right (T x), mul_pow,
      ← (eigBasis hT).sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinner : ⟪eigBasis hT i, T x⟫_ℂ = (eigVal hT i : ℂ) * ⟪eigBasis hT i, x⟫_ℂ := by
      rw [hT.inner_right, apply_eigBasis hT i, inner_smul_left, Complex.conj_ofReal]
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hsq_i : |eigVal hT i| ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [abs_nonneg (eigVal hT i)]) (heig i)
    exact mul_le_mul_of_nonneg_right hsq_i (sq_nonneg _)
  nlinarith [norm_nonneg (T x), mul_nonneg hM (norm_nonneg x)]

/-- Every eigenvalue of a self-adjoint operator `T` satisfies `|eigVal hT i| ≤ ‖T‖`. -/
lemma abs_eigVal_le_norm {T : H →L[ℂ] H} (hT : IsSelfAdjointCLM T) (i : Fin (Module.finrank ℂ H)) :
    |eigVal hT i| ≤ ‖T‖ := by
  have hnorm1 : ‖eigBasis hT i‖ = 1 := (eigBasis hT).orthonormal.1 i
  have h1 := ContinuousLinearMap.le_opNorm T (eigBasis hT i)
  rw [apply_eigBasis hT i, norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm1, mul_one, mul_one] at h1
  exact h1

/-- If a self-adjoint operator `T` has `0 < ‖T‖`, then some eigenvalue attains `|eigVal hT i| = ‖T‖`. -/
lemma exists_abs_eigVal_eq_norm {T : H →L[ℂ] H} (hT : IsSelfAdjointCLM T) (hpos : 0 < ‖T‖) :
    ∃ i : Fin (Module.finrank ℂ H), |eigVal hT i| = ‖T‖ := by
  by_contra hnone
  push Not at hnone
  have hlt : ∀ i : Fin (Module.finrank ℂ H), |eigVal hT i| < ‖T‖ :=
    fun i => lt_of_le_of_ne (abs_eigVal_le_norm hT i) (hnone i)
  by_cases hne : (Finset.univ : Finset (Fin (Module.finrank ℂ H))).Nonempty
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => |eigVal hT i|) hne
    have hle := norm_le_of_eigVal_le hT (abs_nonneg _) (fun i => hi₀ i (Finset.mem_univ i))
    linarith [hlt i₀]
  · have hle := norm_le_of_eigVal_le hT le_rfl (fun i => absurd ⟨i, Finset.mem_univ i⟩ hne)
    linarith

/-- Weyl's eigenvalue localization: every eigenvalue of `A + V` lies within `‖V‖` of some eigenvalue of `A`. -/
lemma weyl_eigVal_localization {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V) (j : Fin (Module.finrank ℂ H)) :
    ∃ i : Fin (Module.finrank ℂ H), |eigVal (hA.add hV) j - eigVal hA i| ≤ ‖V‖ := by
  set H_op := A + V
  set hH := hA.add hV
  set μ : ℝ := eigVal hH j
  set x : H := eigBasis hH j
  have hx1 : ‖x‖ = 1 := (eigBasis hH).orthonormal.1 j
  have hnorm_Ax : ‖A x - (μ : ℂ) • x‖ ≤ ‖V‖ := by
    have h1 : A x - (μ : ℂ) • x = -(V x) := by
      have hHx : (A + V) x = (μ : ℂ) • x := apply_eigBasis hH j
      change A x + V x = (μ : ℂ) • x at hHx
      rw [← hHx]; abel
    rw [h1, norm_neg]
    calc ‖V x‖ ≤ ‖V‖ * ‖x‖ := ContinuousLinearMap.le_opNorm V x
      _ = ‖V‖ := by rw [hx1, mul_one]
  by_contra hfar
  push Not at hfar
  have hsq : ‖V‖ ^ 2 < ‖A x - (μ : ℂ) • x‖ ^ 2 := by
    rw [← (eigBasis hA).sum_sq_norm_inner_right (A x - (μ : ℂ) • x)]
    have h1 : ‖V‖ ^ 2 = ∑ i : Fin (Module.finrank ℂ H), ‖V‖ ^ 2 * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 := by
      rw [← Finset.mul_sum, (eigBasis hA).sum_sq_norm_inner_right x, hx1]; ring
    rw [h1]
    have hnonempty : ∃ i : Fin (Module.finrank ℂ H), 0 < ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin (Module.finrank ℂ H), ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (sq_nonneg _)
      rw [(eigBasis hA).sum_sq_norm_inner_right x, hx1] at h0
      norm_num at h0
    obtain ⟨i₀, hi₀⟩ := hnonempty
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hinner : ⟪eigBasis hA i, A x - (μ : ℂ) • x⟫_ℂ =
          ((eigVal hA i - μ : ℝ) : ℂ) * ⟪eigBasis hA i, x⟫_ℂ := by
        rw [inner_sub_right, hA.inner_right, apply_eigBasis hA i, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
        push_cast; ring
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, abs_sub_comm]
      have hsq_i : ‖V‖ ^ 2 ≤ |μ - eigVal hA i| ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg V, abs_nonneg (μ - eigVal hA i)]) (le_of_lt (hfar i))
      exact mul_le_mul_of_nonneg_right hsq_i (sq_nonneg _)
    · have hinner : ⟪eigBasis hA i₀, A x - (μ : ℂ) • x⟫_ℂ =
          ((eigVal hA i₀ - μ : ℝ) : ℂ) * ⟪eigBasis hA i₀, x⟫_ℂ := by
        rw [inner_sub_right, hA.inner_right, apply_eigBasis hA i₀, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
        push_cast; ring
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, abs_sub_comm]
      have hsq_i : ‖V‖ ^ 2 < |μ - eigVal hA i₀| ^ 2 := by
        nlinarith [norm_nonneg V, abs_nonneg (μ - eigVal hA i₀), hfar i₀]
      exact mul_lt_mul_of_pos_right hsq_i hi₀
  nlinarith [norm_nonneg V, norm_nonneg (A x - (μ : ℂ) • x)]

/-- Core algebraic transfer from `2 ‖P Q (1 - P)‖ ≤ sin(2 θ)` and `‖P (1 - Q)‖ < 1 / √2`
to `‖P (1 - Q)‖ ≤ sin θ`, and exclusion of `‖P (1 - Q)‖ = 1 / √2` whenever `2 ‖P Q (1 - P)‖ < 1`. -/
lemma proj_side_bound_from_sin2theta {P Q : H →L[ℂ] H}
    (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθlt : θ < π / 4)
    (hsin2 : 2 * ‖P * Q * (1 - P)‖ ≤ Real.sin (2 * θ)) :
    ‖P * (1 - Q)‖ ≠ 1 / Real.sqrt 2 ∧
    (‖P * (1 - Q)‖ < 1 / Real.sqrt 2 → ‖P * (1 - Q)‖ ≤ Real.sin θ) := by
  set T : H →L[ℂ] H := P * (1 - Q) * P
  set X : H →L[ℂ] H := P * Q * (1 - P)
  have hT_sa : IsSelfAdjointCLM T := by
    unfold IsSelfAdjointCLM
    have hcomp : T = (P.comp (1 - Q)).comp P := rfl
    rw [hcomp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      hP.selfAdj, hQ.one_sub.selfAdj]
    rfl
  have hT_norm : ‖T‖ = ‖P * (1 - Q)‖ ^ 2 := by
    have h1 : (P * (1 - Q)) * ContinuousLinearMap.adjoint (P * (1 - Q)) = T := by
      have hcomp : P * (1 - Q) = P.comp (1 - Q) := rfl
      rw [hcomp, ContinuousLinearMap.adjoint_comp, hP.selfAdj, hQ.one_sub.selfAdj]
      change P * (1 - Q) * ((1 - Q) * P) = P * (1 - Q) * P
      calc P * (1 - Q) * ((1 - Q) * P) = P * ((1 - Q) * (1 - Q)) * P := by simp only [mul_assoc]
        _ = P * (1 - Q) * P := by rw [hQ.one_sub.idem]
    rw [← h1, norm_mul_adjoint_self]
  have halg : X * ContinuousLinearMap.adjoint X = T - T * T := sin_two_theta_algebra hP hQ
  have hsin2_nn : 0 ≤ Real.sin (2 * θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hT_eig_bounds : ∀ i : Fin (Module.finrank ℂ H),
      0 ≤ eigVal hT_sa i ∧ eigVal hT_sa i ≤ ‖T‖ ∧
      4 * eigVal hT_sa i * (1 - eigVal hT_sa i) ≤ Real.sin (2 * θ) ^ 2 := by
    intro i
    set e := eigBasis hT_sa i
    have he1 : ‖e‖ = 1 := (eigBasis hT_sa).orthonormal.1 i
    have hnn : 0 ≤ eigVal hT_sa i := by
      have h1 : ((eigVal hT_sa i : ℝ) : ℂ) = ⟪(1 - Q) (P e), (1 - Q) (P e)⟫_ℂ := by
        calc ((eigVal hT_sa i : ℝ) : ℂ) = ⟪e, (eigVal hT_sa i : ℂ) • e⟫_ℂ := by
              rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he1]; simp
          _ = ⟪e, T e⟫_ℂ := by rw [apply_eigBasis hT_sa i]
          _ = ⟪e, P ((1 - Q) (P e))⟫_ℂ := rfl
          _ = ⟪P e, (1 - Q) (P e)⟫_ℂ := by
                have := ContinuousLinearMap.adjoint_inner_right P e ((1 - Q) (P e))
                rw [hP.selfAdj] at this; exact this
          _ = ⟪P e, (1 - Q) ((1 - Q) (P e))⟫_ℂ := by
                change ⟪P e, (1 - Q) (P e)⟫_ℂ = ⟪P e, ((1 - Q) * (1 - Q)) (P e)⟫_ℂ
                rw [hQ.one_sub.idem]
          _ = ⟪(1 - Q) (P e), (1 - Q) (P e)⟫_ℂ := by
                have := ContinuousLinearMap.adjoint_inner_right (1 - Q) (P e) ((1 - Q) (P e))
                rw [hQ.one_sub.selfAdj] at this; exact this
      have h2 := congrArg Complex.re h1
      rw [Complex.ofReal_re, re_inner_self_eq_norm_sq] at h2
      rw [h2]; positivity
    have hleT : eigVal hT_sa i ≤ ‖T‖ := by
      have := abs_eigVal_le_norm hT_sa i
      rwa [abs_of_nonneg hnn] at this
    have hT_le1 : ‖T‖ ≤ 1 := by
      rw [hT_norm]
      have hPQ1 : ‖P * (1 - Q)‖ ≤ 1 := by
        calc ‖P * (1 - Q)‖ ≤ ‖P‖ * ‖1 - Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * 1 := mul_le_mul hP.opNorm_le_one hQ.one_sub.opNorm_le_one (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [norm_nonneg (P * (1 - Q))]
    have hprod_le : eigVal hT_sa i * (1 - eigVal hT_sa i) ≤ ‖X‖ ^ 2 := by
      have hTT : (T - T * T) e = ((eigVal hT_sa i * (1 - eigVal hT_sa i) : ℝ) : ℂ) • e := by
        change T e - T (T e) = _
        rw [apply_eigBasis hT_sa i, map_smul, apply_eigBasis hT_sa i, smul_smul, ← sub_smul]
        congr 1; push_cast; ring
      have h1 := ContinuousLinearMap.le_opNorm (T - T * T) e
      rw [hTT, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hnn (by linarith)), he1, mul_one, mul_one, ← halg,
        norm_mul_adjoint_self] at h1
      exact h1
    have h4 : 4 * eigVal hT_sa i * (1 - eigVal hT_sa i) ≤ Real.sin (2 * θ) ^ 2 := by
      have hsin2_sq : (2 * ‖X‖) ^ 2 ≤ Real.sin (2 * θ) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg X]) hsin2
      nlinarith
    exact ⟨hnn, hleT, h4⟩
  have hsin2_lt1 : Real.sin (2 * θ) < 1 := by
    have h1 : Real.sin (2 * θ) < Real.sin (π / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl (by linarith)
    rwa [Real.sin_pi_div_two] at h1
  constructor
  · intro heq
    have hT_half : ‖T‖ = 1 / 2 := by
      rw [hT_norm, heq, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    obtain ⟨i, hi⟩ := exists_abs_eigVal_eq_norm hT_sa (by linarith)
    have ⟨hnn, _, h4⟩ := hT_eig_bounds i
    rw [abs_of_nonneg hnn, hT_half] at hi
    rw [hi] at h4
    nlinarith
  · intro hlt
    have hT_lt : ‖T‖ < 1 / 2 := by
      rw [hT_norm]
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : ‖P * (1 - Q)‖ ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
        nlinarith [norm_nonneg (P * (1 - Q))]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      exact hsq
    set s : ℝ := Real.sin θ ^ 2
    have hsin_lt : Real.sin θ < 1 / Real.sqrt 2 := by
      have h1 : Real.sin θ < Real.sin (π / 4) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθlt
      rw [Real.sin_pi_div_four] at h1
      have h2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
        have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hpos]
        exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
    have hs_lt : s < 1 / 2 := by
      have hsq : Real.sin θ ^ 2 < (1 / Real.sqrt 2) ^ 2 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    have hsin2_id : Real.sin (2 * θ) ^ 2 = 4 * s * (1 - s) := by
      rw [Real.sin_two_mul, mul_pow, mul_pow]
      have hcs := Real.sin_sq_add_cos_sq θ
      dsimp only [s]; nlinarith
    have hT_le_s : ‖T‖ ≤ s := by
      apply norm_le_of_eigVal_le hT_sa (sq_nonneg _)
      intro i
      have ⟨hnn, hleT, h4⟩ := hT_eig_bounds i
      rw [abs_of_nonneg hnn]
      rw [hsin2_id] at h4
      have hτ_lt : eigVal hT_sa i < 1 / 2 := lt_of_le_of_lt hleT hT_lt
      -- 4 τ (1 - τ) ≤ 4 s (1 - s) and τ, s < 1/2 ⟹ τ ≤ s!
      nlinarith
    rw [hT_norm] at hT_le_s
    nlinarith [norm_nonneg (P * (1 - Q))]

/-- Continuity of `t ↦ ‖E_A(σ) - E_{A + t V}(openNbhd σ (d/2))‖` on `[0, 1]` via Theorem 2. -/
private lemma homotopy_proj_continuousOn {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ}
    (hgap : ∀ s ∈ σ, ∀ j, eigVal hA j ∉ σ → d ≤ |s - eigVal hA j|)
    (hV_lt : ‖V‖ < d / 2) :
    ContinuousOn (fun t : ℝ =>
      ‖spectralProj hA σ - spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2))‖) (Icc 0 1) := by
  have hgap_eig : ∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j| :=
    fun i j hi hj => hgap _ hi j hj
  set ε : ℝ := d / 2 - ‖V‖
  have hε : 0 < ε := by simp only [ε]; linarith
  let E₁ : Set ℝ := {x : ℝ | ∃ i, eigVal hA i ∈ σ ∧ |x - eigVal hA i| ≤ ‖V‖}
  let E₂ : Set ℝ := {x : ℝ | ∃ i, eigVal hA i ∉ σ ∧ |x - eigVal hA i| ≤ ‖V‖}
  have hE_sep : ∀ lam ∈ E₁, ∀ μ ∈ E₂, 2 * ε ≤ |lam - μ| := by
    rintro lam ⟨i, hiσ, hiV⟩ μ ⟨j, hjσ, hjV⟩
    have hdist := hgap_eig i j hiσ hjσ
    have htri : |eigVal hA i - eigVal hA j| ≤ |eigVal hA i - lam| + |lam - μ| + |μ - eigVal hA j| := by
      calc |eigVal hA i - eigVal hA j| = |(eigVal hA i - lam) + ((lam - μ) + (μ - eigVal hA j))| := by ring_nf
        _ ≤ |eigVal hA i - lam| + |(lam - μ) + (μ - eigVal hA j)| := abs_add_le _ _
        _ ≤ |eigVal hA i - lam| + (|lam - μ| + |μ - eigVal hA j|) := add_le_add le_rfl (abs_add_le _ _)
        _ = |eigVal hA i - lam| + |lam - μ| + |μ - eigVal hA j| := by ring
    rw [abs_sub_comm (eigVal hA i) lam] at htri
    simp only [ε]; linarith
  have hQt_eq_E1 : ∀ t ∈ Icc (0 : ℝ) 1,
      spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2)) =
      spectralProj (hA.add (hV.real_smul t)) E₁ := by
    intro t ht
    apply spectralProj_eq_of_eig_iff (hA.add (hV.real_smul t))
    intro j
    have hV_t : ‖(t : ℂ) • V‖ ≤ ‖V‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖V‖ ≤ 1 * ‖V‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖V‖ := one_mul _
    obtain ⟨i, hi⟩ := weyl_eigVal_localization hA (hV.real_smul t) j
    have hiV : |eigVal (hA.add (hV.real_smul t)) j - eigVal hA i| ≤ ‖V‖ := le_trans hi hV_t
    constructor
    · rintro ⟨s, hsσ, hs_lt⟩
      by_cases hiσ : eigVal hA i ∈ σ
      · exact ⟨i, hiσ, hiV⟩
      · exfalso
        have hd_le := hgap s hsσ i hiσ
        have htri : |s - eigVal hA i| ≤
            |eigVal (hA.add (hV.real_smul t)) j - s| + |eigVal (hA.add (hV.real_smul t)) j - eigVal hA i| := by
          rw [abs_sub_comm (eigVal (hA.add (hV.real_smul t)) j) s]
          exact abs_sub_le s (eigVal (hA.add (hV.real_smul t)) j) (eigVal hA i)
        linarith
    · rintro ⟨i', hi'σ, hi'V⟩
      exact ⟨eigVal hA i', hi'σ, lt_of_le_of_lt hi'V hV_lt⟩
  have h1Qt_eq_E2 : ∀ t ∈ Icc (0 : ℝ) 1,
      1 - spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2)) =
      spectralProj (hA.add (hV.real_smul t)) E₂ := by
    intro t ht
    rw [← spectralProj_compl (hA.add (hV.real_smul t))]
    apply spectralProj_eq_of_eig_iff (hA.add (hV.real_smul t))
    intro j
    have hV_t : ‖(t : ℂ) • V‖ ≤ ‖V‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖V‖ ≤ 1 * ‖V‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖V‖ := one_mul _
    obtain ⟨i, hi⟩ := weyl_eigVal_localization hA (hV.real_smul t) j
    have hiV : |eigVal (hA.add (hV.real_smul t)) j - eigVal hA i| ≤ ‖V‖ := le_trans hi hV_t
    constructor
    · intro hnot
      by_cases hiσ : eigVal hA i ∈ σ
      · exact absurd ⟨eigVal hA i, hiσ, lt_of_le_of_lt hiV hV_lt⟩ hnot
      · exact ⟨i, hiσ, hiV⟩
    · rintro ⟨i', hi'σ, hi'V⟩ ⟨s, hsσ, hs_lt⟩
      have hd_le := hgap s hsσ i' hi'σ
      have htri : |s - eigVal hA i'| ≤
          |eigVal (hA.add (hV.real_smul t)) j - s| + |eigVal (hA.add (hV.real_smul t)) j - eigVal hA i'| := by
        rw [abs_sub_comm (eigVal (hA.add (hV.real_smul t)) j) s]
        exact abs_sub_le s (eigVal (hA.add (hV.real_smul t)) j) (eigVal hA i')
      linarith
  rw [Metric.continuousOn_iff]
  intro s hs η hη
  set L : ℝ := π / 2 * (‖V‖ / (2 * ε)) + 1
  have hL : 0 < L := by positivity
  set δ₀ : ℝ := min (2 * ε / (‖V‖ + 1)) (η / L)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ₀, hδ₀, fun t ht hst => ?_⟩
  rw [Real.dist_eq] at hst ⊢
  have hdiff_op : (A + (t : ℂ) • V) - (A + (s : ℂ) • V) = ((t - s : ℝ) : ℂ) • V := by
    rw [Complex.ofReal_sub, sub_smul]; abel
  have hdiff_norm : ‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ ≤ |t - s| * ‖V‖ := by
    rw [hdiff_op, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hdiff_le_2eps : ‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ ≤ 2 * ε := by
    have h1 : |t - s| < 2 * ε / (‖V‖ + 1) := lt_of_lt_of_le hst (min_le_left _ _)
    have h2 : |t - s| * ‖V‖ ≤ |t - s| * (‖V‖ + 1) := by nlinarith [abs_nonneg (t - s)]
    have h3 : |t - s| * (‖V‖ + 1) < 2 * ε := by
      have hpos : (0 : ℝ) < ‖V‖ + 1 := by positivity
      exact (lt_div_iff₀ hpos).mp h1
    linarith
  set Qs := spectralProj (hA.add (hV.real_smul s)) (openNbhd σ (d / 2))
  set Qt := spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2))
  have hb1 : ‖Qs * (1 - Qt)‖ ≤ Real.sin (π / 2 * (‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε))) := by
    change ‖spectralProj (hA.add (hV.real_smul s)) (openNbhd σ (d / 2)) *
      (1 - spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2)))‖ ≤ _
    rw [hQt_eq_E1 s hs, h1Qt_eq_E2 t ht]
    exact sharp_nonlinear_bdm (hA.add (hV.real_smul s)) (hA.add (hV.real_smul t)) (by linarith) hE_sep hdiff_le_2eps
  have hb2 : ‖(1 - Qs) * Qt‖ ≤ Real.sin (π / 2 * (‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε))) := by
    have hE_sep' : ∀ lam ∈ E₂, ∀ μ ∈ E₁, 2 * ε ≤ |lam - μ| := fun lam hlam μ hμ => by
      rw [abs_sub_comm]; exact hE_sep μ hμ lam hlam
    change ‖(1 - spectralProj (hA.add (hV.real_smul s)) (openNbhd σ (d / 2))) *
      spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2))‖ ≤ _
    rw [h1Qt_eq_E2 s hs, hQt_eq_E1 t ht]
    exact sharp_nonlinear_bdm (hA.add (hV.real_smul s)) (hA.add (hV.real_smul t)) (by linarith) hE_sep' hdiff_le_2eps
  have hQt_diff : ‖Qs - Qt‖ ≤ Real.sin (π / 2 * (‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε))) := by
    rw [norm_sub_proj_eq_max (spectralProj_isOrthoProj _ _) (spectralProj_isOrthoProj _ _)]
    exact max_le hb1 hb2
  have hsin_le : Real.sin (π / 2 * (‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε))) ≤
      π / 2 * (‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε)) :=
    Real.sin_le (by positivity)
  have htri_norm : |‖spectralProj hA σ - Qt‖ - ‖spectralProj hA σ - Qs‖| ≤ ‖Qs - Qt‖ := by
    calc |‖spectralProj hA σ - Qt‖ - ‖spectralProj hA σ - Qs‖|
        ≤ ‖(spectralProj hA σ - Qt) - (spectralProj hA σ - Qs)‖ := abs_norm_sub_norm_le _ _
      _ = ‖Qs - Qt‖ := by congr 1; abel
  have hbound1 : π / 2 * (‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε)) ≤ |t - s| * L := by
    have h1 : ‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε) ≤ |t - s| * (‖V‖ / (2 * ε)) := by
      calc ‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε) ≤ (|t - s| * ‖V‖) / (2 * ε) :=
            div_le_div_of_nonneg_right hdiff_norm (by positivity)
        _ = |t - s| * (‖V‖ / (2 * ε)) := by ring
    have h2 : π / 2 * (‖(A + (t : ℂ) • V) - (A + (s : ℂ) • V)‖ / (2 * ε)) ≤
        |t - s| * (π / 2 * (‖V‖ / (2 * ε))) := by
      have hpi0 : (0 : ℝ) ≤ π / 2 := by positivity
      nlinarith
    have h3 : |t - s| * (π / 2 * (‖V‖ / (2 * ε))) ≤ |t - s| * L := by
      dsimp only [L]; nlinarith [abs_nonneg (t - s)]
    linarith
  have hst_lt : |t - s| < η / L := lt_of_lt_of_le hst (min_le_right _ _)
  have hlt_eta : |t - s| * L < η := (lt_div_iff₀ hL).mp hst_lt
  linarith

/-- Symmetry of `‖P Q (1 - P)‖` under `(P, Q) ↦ (1 - P, 1 - Q)`. -/
private lemma norm_compl_proj_sin2 {P Q : H →L[ℂ] H} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    ‖(1 - P) * (1 - Q) * (1 - (1 - P))‖ = ‖P * Q * (1 - P)‖ := by
  have h1 : (1 - P) * (1 - Q) * (1 - (1 - P)) = -((1 - P) * Q * P) := by
    have h1PP : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP.idem, sub_self]
    rw [sub_sub_cancel, mul_sub, mul_one, sub_mul, h1PP, zero_sub]
  have h2 : ContinuousLinearMap.adjoint (P * Q * (1 - P)) = (1 - P) * Q * P := by
    change ContinuousLinearMap.adjoint ((P.comp Q).comp (1 - P)) = ((1 - P).comp Q).comp P
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      hP.selfAdj, hQ.selfAdj, hP.one_sub.selfAdj]
    exact (ContinuousLinearMap.comp_assoc (1 - P) Q P).symm
  rw [h1, norm_neg, ← h2, ContinuousLinearMap.adjoint.norm_map]

/-- Helper: `sin 2Θ` bounds along the linear homotopy `A + t V` for `t ∈ [0, 1]`. -/
private lemma homotopy_sin2_bounds {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ σ, ∀ j, eigVal hA j ∉ σ → d ≤ |s - eigVal hA j|)
    (hV_lt : ‖V‖ < d / 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let P := spectralProj hA σ
    let Qt := spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2))
    let θ := π / 2 * (t * ‖V‖ / d)
    0 ≤ θ ∧ θ < π / 4 ∧
    2 * ‖P * Qt * (1 - P)‖ ≤ Real.sin (2 * θ) ∧
    2 * ‖(1 - P) * (1 - Qt) * (1 - (1 - P))‖ ≤ Real.sin (2 * θ) := by
  intro P Qt θ
  have hP : IsOrthoProj P := spectralProj_isOrthoProj hA σ
  have hQt : IsOrthoProj Qt := spectralProj_isOrthoProj (hA.add (hV.real_smul t)) _
  have hgap_eig : ∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j| :=
    fun i j hi hj => hgap _ hi j hj
  have hVt_norm : ‖(t : ℂ) • V‖ = t * ‖V‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hVt_lt : t * ‖V‖ < d / 2 := by
    have h1 : t * ‖V‖ ≤ 1 * ‖V‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
    linarith
  have hθ0 : 0 ≤ θ := by
    simp only [θ]
    exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg ht.1 (norm_nonneg _)) (le_of_lt hd))
  have hθlt : θ < π / 4 := by
    have hfrac : t * ‖V‖ / d < 1 / 2 := by rw [div_lt_iff₀ hd]; linarith
    simp only [θ]; nlinarith [Real.pi_pos]
  have hcomm_t : Qt * (A + (t : ℂ) • V) = (A + (t : ℂ) • V) * Qt :=
    spectralProj_comm (hA.add (hV.real_smul t)) (openNbhd σ (d / 2))
  have hthm3 := sharp_nonlinear_sin2theta hA (hV.real_smul t) hd hgap_eig
    (by rw [hVt_norm]; exact le_of_lt hVt_lt) hQt hcomm_t
  rw [hVt_norm] at hthm3
  have h2θ : π * (t * ‖V‖ / d) = 2 * θ := by simp only [θ]; ring
  rw [h2θ] at hthm3
  exact ⟨hθ0, hθlt, hthm3, by rw [norm_compl_proj_sin2 hP hQt]; exact hthm3⟩

/-- Abstract IVT barrier: a continuous path on `[0, 1]` starting at `0` and avoiding `1 / √2` stays `< 1 / √2`. -/
private lemma ivt_barrier_lt {g : ℝ → ℝ} (hcont : ContinuousOn g (Icc 0 1))
    (hg0 : g 0 = 0) (hne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 1 / Real.sqrt 2) :
    g 1 < 1 / Real.sqrt 2 := by
  by_contra hge
  push Not at hge
  have hmem : (1 / Real.sqrt 2 : ℝ) ∈ Icc (g 0) (g 1) := by
    rw [hg0]; exact ⟨by positivity, hge⟩
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont hmem
  exact hne t ht_mem ht_eq

/-- **Theorem 4 (Sharp Resolution of `SP-01` with the Exact Pointwise Bound `< 1 / √2`)**:
Let `A, V` be self-adjoint on `H`, `P = E_A(σ)` with `dist(σ, σ(A) \ σ) ≥ d > 0`
(i.e. `∀ s ∈ σ, ∀ j, eigVal hA j ∉ σ → d ≤ |s - eigVal hA j|`),
`‖V‖ < d / 2`, and `Q = E_{A+V}(openNbhd σ (d / 2))`.
Then `‖P - Q‖ ≤ sin(π / 2 * (‖V‖ / d))` and `‖P - Q‖ < 1 / √2`. -/
theorem sharp_sp01_resolution {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ σ, ∀ j, eigVal hA j ∉ σ → d ≤ |s - eigVal hA j|)
    (hV_lt : ‖V‖ < d / 2) :
    let Q := spectralProj (hA.add hV) (openNbhd σ (d / 2))
    ‖spectralProj hA σ - Q‖ ≤ Real.sin (π / 2 * (‖V‖ / d)) ∧
    ‖spectralProj hA σ - Q‖ < 1 / Real.sqrt 2 := by
  intro Q
  set P := spectralProj hA σ
  have hP : IsOrthoProj P := spectralProj_isOrthoProj hA σ
  have hQ : IsOrthoProj Q := spectralProj_isOrthoProj (hA.add hV) _
  let Qt : ℝ → (H →L[ℂ] H) := fun t => spectralProj (hA.add (hV.real_smul t)) (openNbhd σ (d / 2))
  have hcont_g : ContinuousOn (fun t : ℝ => ‖P - Qt t‖) (Icc 0 1) :=
    homotopy_proj_continuousOn hA hV hgap hV_lt
  have hg0 : ‖P - Qt 0‖ = 0 := by
    have hQ0 : Qt 0 = P := by
      have heq_proj : Qt 0 = spectralProj hA (openNbhd σ (d / 2)) :=
        spectralProj_congr_op (hA.add (hV.real_smul 0)) hA (by simp) _
      rw [heq_proj]
      apply spectralProj_eq_of_eig_iff hA
      intro j
      constructor
      · rintro ⟨s, hsσ, hs_lt⟩
        by_contra hnot
        have hd_le := hgap s hsσ j hnot
        rw [abs_sub_comm] at hd_le; linarith
      · intro hjσ
        exact ⟨eigVal hA j, hjσ, by simp [hd]⟩
    rw [hQ0, sub_self, norm_zero]
  have hg1 : Qt 1 = Q :=
    spectralProj_congr_op (hA.add (hV.real_smul 1)) (hA.add hV) (by simp) _
  have hne_half : ∀ t ∈ Icc (0 : ℝ) 1, ‖P - Qt t‖ ≠ 1 / Real.sqrt 2 := by
    intro t ht heq
    have hQt : IsOrthoProj (Qt t) := spectralProj_isOrthoProj (hA.add (hV.real_smul t)) _
    obtain ⟨hθ0, hθlt, h1, h2⟩ := homotopy_sin2_bounds hA hV hd hgap hV_lt ht
    have hs1 := (proj_side_bound_from_sin2theta hP hQt hθ0 hθlt h1).1
    have hs2 := (proj_side_bound_from_sin2theta hP.one_sub hQt.one_sub hθ0 hθlt h2).1
    rw [sub_sub_cancel] at hs2
    rw [norm_sub_proj_eq_max hP hQt] at heq
    rcases max_choice ‖P * (1 - Qt t)‖ ‖(1 - P) * Qt t‖ with hmax | hmax
    · rw [hmax] at heq; exact hs1 heq
    · rw [hmax] at heq; exact hs2 heq
  have hlt_sqrt2 : ‖P - Q‖ < 1 / Real.sqrt 2 := by
    rw [← hg1]
    exact ivt_barrier_lt hcont_g hg0 hne_half
  obtain ⟨hθ0, hθlt, h1, h2⟩ := homotopy_sin2_bounds hA hV hd hgap hV_lt ⟨zero_le_one, le_rfl⟩
  simp only [one_mul] at hθ0 hθlt h1 h2
  change 2 * ‖P * Qt 1 * (1 - P)‖ ≤ _ at h1
  change 2 * ‖(1 - P) * (1 - Qt 1) * (1 - (1 - P))‖ ≤ _ at h2
  rw [hg1] at h1 h2
  have hmax_lt : max ‖P * (1 - Q)‖ ‖(1 - P) * Q‖ < 1 / Real.sqrt 2 := by
    rwa [← norm_sub_proj_eq_max hP hQ]
  have hb1 := (proj_side_bound_from_sin2theta hP hQ hθ0 hθlt h1).2
    (lt_of_le_of_lt (le_max_left _ _) hmax_lt)
  have hb2 := (proj_side_bound_from_sin2theta hP.one_sub hQ.one_sub hθ0 hθlt h2).2
    (by rw [sub_sub_cancel]; exact lt_of_le_of_lt (le_max_right _ _) hmax_lt)
  rw [sub_sub_cancel] at hb2
  refine ⟨?_, hlt_sqrt2⟩
  rw [norm_sub_proj_eq_max hP hQ]
  exact max_le hb1 hb2

/-! ### Section 7: Off-diagonal spectral localization and Corollary 5 (`SP-02`) -/

/-- Sharp off-diagonal spectral localization (Kostrykin–Makarov–Motovilov quadratic bound):
if `V` is off-diagonal w.r.t. `P = E_A(σ)` (`P V P = 0` and `(1 - P) V (1 - P) = 0`),
then every eigenvalue `μ` of `A + V` satisfies `Δ (Δ + d) ≤ ‖V‖^2` where `Δ = min_i |μ - eigVal hA i|`,
hence `∃ i, |μ - eigVal hA i| ≤ (√(d^2 + 4 ‖V‖^2) - d) / 2`. -/
theorem off_diagonal_spectral_localization {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j|)
    (hoff1 : spectralProj hA σ * V * spectralProj hA σ = 0)
    (hoff2 : (1 - spectralProj hA σ) * V * (1 - spectralProj hA σ) = 0)
    (j : Fin (Module.finrank ℂ H)) :
    ∃ i : Fin (Module.finrank ℂ H),
      |eigVal (hA.add hV) j - eigVal hA i| ≤ (Real.sqrt (d ^ 2 + 4 * ‖V‖ ^ 2) - d) / 2 := by
  set P := spectralProj hA σ
  set hH := hA.add hV
  set μ : ℝ := eigVal hH j
  set x : H := eigBasis hH j
  have hx1 : ‖x‖ = 1 := (eigBasis hH).orthonormal.1 j
  set δ_off : ℝ := (Real.sqrt (d ^ 2 + 4 * ‖V‖ ^ 2) - d) / 2
  by_contra hfar
  push Not at hfar
  have hδ_nn : 0 ≤ δ_off := by
    have h1 : d ≤ Real.sqrt (d ^ 2 + 4 * ‖V‖ ^ 2) := by
      have : d ^ 2 ≤ d ^ 2 + 4 * ‖V‖ ^ 2 := by linarith [sq_nonneg ‖V‖]
      calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq (le_of_lt hd)).symm
        _ ≤ Real.sqrt (d ^ 2 + 4 * ‖V‖ ^ 2) := Real.sqrt_le_sqrt this
    simp only [δ_off]; linarith
  -- Since Fin n is finite (and nonempty since j exists), let Δ = min_i |μ - λ_i| > δ_off ≥ 0!
  have huniv_ne : (Finset.univ : Finset (Fin (Module.finrank ℂ H))).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ (fun i => |μ - eigVal hA i|) huniv_ne
  set Δ : ℝ := |μ - eigVal hA i_min|
  have hΔ_gt : δ_off < Δ := hfar i_min
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt hδ_nn hΔ_gt
  have hΔ_le : ∀ i, Δ ≤ |μ - eigVal hA i| := fun i => hi_min i (Finset.mem_univ i)
  have hΔ_quad : ‖V‖ ^ 2 < Δ * (Δ + d) := by
    have h1 : Real.sqrt (d ^ 2 + 4 * ‖V‖ ^ 2) < 2 * Δ + d := by simp only [δ_off] at hΔ_gt; linarith
    have h2 : d ^ 2 + 4 * ‖V‖ ^ 2 < (2 * Δ + d) ^ 2 := by
      have hsq : Real.sqrt (d ^ 2 + 4 * ‖V‖ ^ 2) ^ 2 < (2 * Δ + d) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (d ^ 2 + 4 * ‖V‖ ^ 2)]
      rwa [Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  -- Split x = x₊ + x₋ + y₊ + y₋ according to (σ vs σᶜ) × (> μ vs < μ)!
  let P_pos := spectralProj hA (σ ∩ Ioi μ)
  let P_neg := spectralProj hA (σ ∩ Iio μ)
  let Q_pos := spectralProj hA (σᶜ ∩ Ioi μ)
  let Q_neg := spectralProj hA (σᶜ ∩ Iio μ)
  set xp : H := P_pos x
  set xm : H := P_neg x
  set yp : H := Q_pos x
  set ym : H := Q_neg x
  have hne_mu : ∀ i, eigVal hA i ≠ μ := fun i heq => by
    have := hΔ_le i; rw [heq, sub_self, abs_zero] at this; linarith
  have hx_split : xp + xm + yp + ym = x := by
    simp only [xp, xm, yp, ym, P_pos, P_neg, Q_pos, Q_neg, spectralProj_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    conv_rhs => rw [← (eigBasis hA).sum_repr' x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_gt_of_ne (hne_mu i) with hlt | hgt
    · by_cases hi : eigVal hA i ∈ σ <;>
        simp [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iio, hi, hlt, not_lt_of_gt hlt]
    · by_cases hi : eigVal hA i ∈ σ <;>
        simp [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iio, hi, hgt, not_lt_of_gt hgt]
  have hP_xp : P xp = xp := by
    classical
    dsimp only [P, xp]
    conv_lhs => rw [spectralProj_apply]
    conv_rhs => rw [spectralProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eigBasis_spectralProj]
    by_cases h1 : eigVal hA i ∈ σ <;> by_cases h2 : μ < eigVal hA i <;> simp [h1, h2]
  have hP_xm : P xm = xm := by
    classical
    dsimp only [P, xm]
    conv_lhs => rw [spectralProj_apply]
    conv_rhs => rw [spectralProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eigBasis_spectralProj]
    by_cases h1 : eigVal hA i ∈ σ <;> by_cases h2 : eigVal hA i < μ <;> simp [h1, h2]
  have h1P_yp : (1 - P) yp = yp := by
    classical
    dsimp only [P, yp]
    rw [← spectralProj_compl hA σ]
    conv_lhs => rw [spectralProj_apply]
    conv_rhs => rw [spectralProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eigBasis_spectralProj]
    by_cases h1 : eigVal hA i ∈ σ <;> by_cases h2 : μ < eigVal hA i <;> simp [h1, h2]
  have h1P_ym : (1 - P) ym = ym := by
    classical
    dsimp only [P, ym]
    rw [← spectralProj_compl hA σ]
    conv_lhs => rw [spectralProj_apply]
    conv_rhs => rw [spectralProj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eigBasis_spectralProj]
    by_cases h1 : eigVal hA i ∈ σ <;> by_cases h2 : eigVal hA i < μ <;> simp [h1, h2]
  -- Define sign-flipped test vector z = xp - xm + yp - ym
  set z : H := xp - xm + yp - ym
  -- Since (A + V) x = μ x, we have Re ⟪z, (A - μ) x + V x⟫ = 0!
  have hzero_eq : RCLike.re ⟪z, A x - (μ : ℂ) • x⟫_ℂ + RCLike.re ⟪z, V x⟫_ℂ = 0 := by
    have hHx : A x - (μ : ℂ) • x + V x = 0 := by
      have h1 : (A + V) x = (μ : ℂ) • x := apply_eigBasis hH j
      change A x + V x = (μ : ℂ) • x at h1
      rw [sub_add_eq_add_sub, h1, sub_self]
    rw [← map_add, ← inner_add_right, hHx, inner_zero_right, map_zero]
  -- Evaluate Re ⟪z, V x⟫ = 2 Re ⟪xp, V yp⟫ - 2 Re ⟪xm, V ym⟫!
  have hV_term : RCLike.re ⟪z, V x⟫_ℂ = 2 * RCLike.re ⟪xp, V yp⟫_ℂ - 2 * RCLike.re ⟪xm, V ym⟫_ℂ := by
    have hP_sa : ContinuousLinearMap.adjoint P = P := (spectralProj_isOrthoProj hA σ).selfAdj
    have h1P_sa : ContinuousLinearMap.adjoint (1 - P) = 1 - P := (spectralProj_isOrthoProj hA σ).one_sub.selfAdj
    have hPP0 : ∀ u v : H, P u = u → P v = v → ⟪u, V v⟫_ℂ = 0 := fun u v hu hv => by
      calc ⟪u, V v⟫_ℂ = ⟪P u, V (P v)⟫_ℂ := by rw [hu, hv]
        _ = ⟪u, P (V (P v))⟫_ℂ := by
              have := ContinuousLinearMap.adjoint_inner_right P u (V (P v))
              rw [hP_sa] at this; exact this.symm
        _ = ⟪u, (P * V * P) v⟫_ℂ := rfl
        _ = 0 := by rw [hoff1]; simp
    have hQQ0 : ∀ u v : H, (1 - P) u = u → (1 - P) v = v → ⟪u, V v⟫_ℂ = 0 := fun u v hu hv => by
      calc ⟪u, V v⟫_ℂ = ⟪(1 - P) u, V ((1 - P) v)⟫_ℂ := by rw [hu, hv]
        _ = ⟪u, (1 - P) (V ((1 - P) v))⟫_ℂ := by
              have := ContinuousLinearMap.adjoint_inner_right (1 - P) u (V ((1 - P) v))
              rw [h1P_sa] at this; exact this.symm
        _ = ⟪u, ((1 - P) * V * (1 - P)) v⟫_ℂ := rfl
        _ = 0 := by rw [hoff2]; simp
    have hVsym : ∀ u v : H, RCLike.re ⟪u, V v⟫_ℂ = RCLike.re ⟪v, V u⟫_ℂ := fun u v => by
      rw [hV.inner_right u v, inner_re_symm]
    rw [← hx_split]
    simp only [z, map_add, inner_add_left, inner_sub_left, inner_add_right,
      hPP0 xp xp hP_xp hP_xp, hPP0 xp xm hP_xp hP_xm, hPP0 xm xp hP_xm hP_xp, hPP0 xm xm hP_xm hP_xm,
      hQQ0 yp yp h1P_yp h1P_yp, hQQ0 yp ym h1P_yp h1P_ym, hQQ0 ym yp h1P_ym h1P_yp, hQQ0 ym ym h1P_ym h1P_ym]
    simp only [map_add, map_sub, map_zero]
    rw [hVsym yp xp, hVsym ym xp, hVsym yp xm, hVsym ym xm]
    ring
  -- Evaluate Re ⟪z, (A - μ) x⟫ in the eigenbasis of A: ∑_i |λ_i - μ| ‖⟪e_i, x⟫‖^2!
  have hA_term : RCLike.re ⟪z, A x - (μ : ℂ) • x⟫_ℂ =
      (∑ i, if eigVal hA i ∈ σ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
      (∑ i, if eigVal hA i ∈ σᶜ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
      (∑ i, if eigVal hA i ∈ σ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
      (∑ i, if eigVal hA i ∈ σᶜ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) := by
    classical
    have hinner_eq := (eigBasis hA).sum_inner_mul_inner z (A x - (μ : ℂ) • x)
    have hre := congrArg Complex.re hinner_eq.symm
    change (⟪z, A x - (μ : ℂ) • x⟫_ℂ).re = _
    rw [hre, Complex.re_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAx_i : ⟪eigBasis hA i, A x - (μ : ℂ) • x⟫_ℂ =
        ((eigVal hA i - μ : ℝ) : ℂ) * ⟪eigBasis hA i, x⟫_ℂ := by
      rw [inner_sub_right, hA.inner_right, apply_eigBasis hA i, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      push_cast; ring
    have hz_i : ⟪z, eigBasis hA i⟫_ℂ =
        (if eigVal hA i ∈ σ ∩ Ioi μ then starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ else 0) -
        (if eigVal hA i ∈ σ ∩ Iio μ then starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ else 0) +
        (if eigVal hA i ∈ σᶜ ∩ Ioi μ then starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ else 0) -
        (if eigVal hA i ∈ σᶜ ∩ Iio μ then starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ else 0) := by
      rw [← inner_conj_symm z (eigBasis hA i)]
      simp only [z, xp, xm, yp, ym, inner_add_right, inner_sub_right, map_add, map_sub]
      rw [inner_eigBasis_spectralProj, inner_eigBasis_spectralProj,
        inner_eigBasis_spectralProj, inner_eigBasis_spectralProj]
      simp only [apply_ite (starRingEnd ℂ), map_zero]
    rw [hAx_i, hz_i]
    have hconj_mul : starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ * ⟪eigBasis hA i, x⟫_ℂ =
        ((‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rcases lt_or_gt_of_ne (hne_mu i) with hlt | hgt
    · by_cases hi : eigVal hA i ∈ σ
      · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iio, hi, hlt,
          not_lt_of_gt hlt, not_true_eq_false, and_self, and_false, false_and, ↓reduceIte,
          sub_zero, zero_sub, add_zero, zero_add, neg_mul]
        have hcalc : -(starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ * (((eigVal hA i - μ : ℝ) : ℂ) * ⟪eigBasis hA i, x⟫_ℂ)) =
            (((μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← hconj_mul]; push_cast; ring
        rw [hcalc, Complex.ofReal_re]
      · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iio, hi, hlt,
          not_lt_of_gt hlt, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
          sub_zero, zero_sub, add_zero, zero_add, neg_mul]
        have hcalc : -(starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ * (((eigVal hA i - μ : ℝ) : ℂ) * ⟪eigBasis hA i, x⟫_ℂ)) =
            (((μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← hconj_mul]; push_cast; ring
        rw [hcalc, Complex.ofReal_re]
    · by_cases hi : eigVal hA i ∈ σ
      · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iio, hi, hgt,
          not_lt_of_gt hgt, not_true_eq_false, and_self, and_false, false_and, ↓reduceIte,
          sub_zero, zero_sub, add_zero, zero_add, neg_mul]
        have hcalc : starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ * (((eigVal hA i - μ : ℝ) : ℂ) * ⟪eigBasis hA i, x⟫_ℂ) =
            (((eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← hconj_mul]; ring
        rw [hcalc, Complex.ofReal_re]
      · simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioi, Set.mem_Iio, hi, hgt,
          not_lt_of_gt hgt, not_false_eq_true, and_self, and_false, false_and, ↓reduceIte,
          sub_zero, zero_sub, add_zero, zero_add, neg_mul]
        have hcalc : starRingEnd ℂ ⟪eigBasis hA i, x⟫_ℂ * (((eigVal hA i - μ : ℝ) : ℂ) * ⟪eigBasis hA i, x⟫_ℂ) =
            (((eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← hconj_mul]; ring
        rw [hcalc, Complex.ofReal_re]
  -- Helper: for either side (+ or -), the quadratic form is ≥ 0, and strictly > 0 if either component is nonzero!
  have hnorm_sq_proj : ∀ S : Set ℝ,
      ‖spectralProj hA S x‖ ^ 2 = ∑ i, if eigVal hA i ∈ S then ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
    intro S
    rw [← (eigBasis hA).sum_sq_norm_inner_right (spectralProj hA S x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_eigBasis_spectralProj]
    split_ifs <;> simp
  -- Positive side (+):
  have hpos_pair :
      (∑ i, if eigVal hA i ∈ σ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
      (∑ i, if eigVal hA i ∈ σᶜ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
      2 * RCLike.re ⟪xp, V yp⟫_ℂ ≥ 0 ∧
      ((xp ≠ 0 ∨ yp ≠ 0) →
        (∑ i, if eigVal hA i ∈ σ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
        (∑ i, if eigVal hA i ∈ σᶜ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
        2 * RCLike.re ⟪xp, V yp⟫_ℂ > 0) := by
    by_cases hxp0 : xp = 0
    · by_cases hyp0 : yp = 0
      · have hs1 : (∑ i, if eigVal hA i ∈ σ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Ioi.mp h.2]) (sq_nonneg _)
            · rfl
        have hs2 : (∑ i, if eigVal hA i ∈ σᶜ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Ioi.mp h.2]) (sq_nonneg _)
            · rfl
        rw [hxp0, hyp0, inner_zero_left, map_zero, mul_zero, add_zero]
        exact ⟨by linarith, fun h => by rcases h with h | h <;> contradiction⟩
      · have hs1 : (∑ i, if eigVal hA i ∈ σ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Ioi.mp h.2]) (sq_nonneg _)
            · rfl
        have hs2 : Δ * ‖yp‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σᶜ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [yp, Q_pos]
          rw [hnorm_sq_proj (σᶜ ∩ Ioi μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σᶜ ∩ Ioi μ
          · simp only [h, ↓reduceIte]
            have hle : Δ ≤ eigVal hA i - μ := by
              have := hΔ_le i; rw [abs_sub_comm, abs_of_pos (by linarith [Set.mem_Ioi.mp h.2])] at this; exact this
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · simp [h]
        have hyp_pos : 0 < ‖yp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyp0)
        rw [hxp0, inner_zero_left, map_zero, mul_zero, add_zero]
        have hgt : 0 < Δ * ‖yp‖ ^ 2 := mul_pos hΔ_pos hyp_pos
        exact ⟨by linarith, fun _ => by linarith⟩
    · by_cases hyp0 : yp = 0
      · have hs2 : (∑ i, if eigVal hA i ∈ σᶜ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Ioi.mp h.2]) (sq_nonneg _)
            · rfl
        have hs1 : Δ * ‖xp‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [xp, P_pos]
          rw [hnorm_sq_proj (σ ∩ Ioi μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σ ∩ Ioi μ
          · simp only [h, ↓reduceIte]
            have hle : Δ ≤ eigVal hA i - μ := by
              have := hΔ_le i; rw [abs_sub_comm, abs_of_pos (by linarith [Set.mem_Ioi.mp h.2])] at this; exact this
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · simp [h]
        have hxp_pos : 0 < ‖xp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxp0)
        rw [hyp0, map_zero, inner_zero_right, map_zero, mul_zero, add_zero]
        have hgt : 0 < Δ * ‖xp‖ ^ 2 := mul_pos hΔ_pos hxp_pos
        exact ⟨by linarith, fun _ => by linarith⟩
      · -- Both xp ≠ 0 and yp ≠ 0: get minimum eigenvalue gap a₊, b₊ with |a₊ - b₊| ≥ d!
        let S1 := Finset.univ.filter (fun i => eigVal hA i ∈ σ ∩ Ioi μ)
        let S2 := Finset.univ.filter (fun i => eigVal hA i ∈ σᶜ ∩ Ioi μ)
        have hS1_ne : S1.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ‖xp‖ ^ 2 = 0 := by
            dsimp only [xp, P_pos]
            rw [hnorm_sq_proj (σ ∩ Ioi μ)]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases h : eigVal hA i ∈ σ ∩ Ioi μ
            · exfalso; have : i ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩; rw [hemp] at this; exact Finset.notMem_empty i this
            · simp [h]
          exact hxp0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        have hS2_ne : S2.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ‖yp‖ ^ 2 = 0 := by
            dsimp only [yp, Q_pos]
            rw [hnorm_sq_proj (σᶜ ∩ Ioi μ)]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases h : eigVal hA i ∈ σᶜ ∩ Ioi μ
            · exfalso; have : i ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩; rw [hemp] at this; exact Finset.notMem_empty i this
            · simp [h]
          exact hyp0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        obtain ⟨i1, hi1_mem, hi1_min⟩ := Finset.exists_min_image S1 (fun i => eigVal hA i - μ) hS1_ne
        obtain ⟨i2, hi2_mem, hi2_min⟩ := Finset.exists_min_image S2 (fun i => eigVal hA i - μ) hS2_ne
        set a : ℝ := eigVal hA i1 - μ
        set b : ℝ := eigVal hA i2 - μ
        have hi1_prop := (Finset.mem_filter.mp hi1_mem).2
        have hi2_prop := (Finset.mem_filter.mp hi2_mem).2
        have ha_ge : Δ ≤ a := by
          have := hΔ_le i1; rw [abs_sub_comm, abs_of_pos (by linarith [Set.mem_Ioi.mp hi1_prop.2])] at this; exact this
        have hb_ge : Δ ≤ b := by
          have := hΔ_le i2; rw [abs_sub_comm, abs_of_pos (by linarith [Set.mem_Ioi.mp hi2_prop.2])] at this; exact this
        have hab_sep : d ≤ |a - b| := by
          have heq : a - b = eigVal hA i1 - eigVal hA i2 := by dsimp only [a, b]; ring
          rw [heq]; exact hgap i1 i2 hi1_prop.1 hi2_prop.1
        have hab_prod : ‖V‖ ^ 2 < a * b := by
          have hmin : Δ * (Δ + d) ≤ a * b := by
            rcases le_or_gt a b with hle | hgt
            · rw [abs_of_nonpos (by linarith)] at hab_sep
              have hb_ge2 : Δ + d ≤ b := by linarith
              nlinarith
            · rw [abs_of_pos (by linarith)] at hab_sep
              have ha_ge2 : Δ + d ≤ a := by linarith
              nlinarith
          linarith
        have hs1 : a * ‖xp‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [xp, P_pos]
          rw [hnorm_sq_proj (σ ∩ Ioi μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σ ∩ Ioi μ
          · simp only [h, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hi1_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (sq_nonneg _)
          · simp [h]
        have hs2 : b * ‖yp‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σᶜ ∩ Ioi μ then (eigVal hA i - μ) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [yp, Q_pos]
          rw [hnorm_sq_proj (σᶜ ∩ Ioi μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σᶜ ∩ Ioi μ
          · simp only [h, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hi2_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (sq_nonneg _)
          · simp [h]
        have hcs : -(2 * ‖V‖ * ‖xp‖ * ‖yp‖) ≤ 2 * RCLike.re ⟪xp, V yp⟫_ℂ := by
          have h1 : |RCLike.re ⟪xp, V yp⟫_ℂ| ≤ ‖V‖ * ‖xp‖ * ‖yp‖ := by
            calc |RCLike.re ⟪xp, V yp⟫_ℂ| ≤ ‖⟪xp, V yp⟫_ℂ‖ := Complex.abs_re_le_norm _
              _ ≤ ‖xp‖ * ‖V yp‖ := norm_inner_le_norm _ _
              _ ≤ ‖xp‖ * (‖V‖ * ‖yp‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ = ‖V‖ * ‖xp‖ * ‖yp‖ := by ring
          linarith [(abs_le.mp h1).1]
        have hstrict : 0 < a * ‖xp‖ ^ 2 + b * ‖yp‖ ^ 2 - 2 * ‖V‖ * ‖xp‖ * ‖yp‖ := by
          have ha_pos : 0 < a := lt_of_lt_of_le hΔ_pos ha_ge
          have hxp_pos : 0 < ‖xp‖ := norm_pos_iff.mpr hxp0
          have hyp_pos : 0 < ‖yp‖ := norm_pos_iff.mpr hyp0
          have hmul_pos : 0 < (a * ‖xp‖ - ‖V‖ * ‖yp‖) ^ 2 + (a * b - ‖V‖ ^ 2) * ‖yp‖ ^ 2 := by
            have h2 : 0 < (a * b - ‖V‖ ^ 2) * ‖yp‖ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hyp_pos)
            linarith [sq_nonneg (a * ‖xp‖ - ‖V‖ * ‖yp‖)]
          have hid : a * (a * ‖xp‖ ^ 2 + b * ‖yp‖ ^ 2 - 2 * ‖V‖ * ‖xp‖ * ‖yp‖) =
              (a * ‖xp‖ - ‖V‖ * ‖yp‖) ^ 2 + (a * b - ‖V‖ ^ 2) * ‖yp‖ ^ 2 := by ring
          nlinarith
        exact ⟨by linarith, fun _ => by linarith⟩
  -- Negative side (-): identical!
  have hneg_pair :
      (∑ i, if eigVal hA i ∈ σ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
      (∑ i, if eigVal hA i ∈ σᶜ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) -
      2 * RCLike.re ⟪xm, V ym⟫_ℂ ≥ 0 ∧
      ((xm ≠ 0 ∨ ym ≠ 0) →
        (∑ i, if eigVal hA i ∈ σ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) +
        (∑ i, if eigVal hA i ∈ σᶜ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) -
        2 * RCLike.re ⟪xm, V ym⟫_ℂ > 0) := by
    by_cases hxm0 : xm = 0
    · by_cases hym0 : ym = 0
      · have hs1 : (∑ i, if eigVal hA i ∈ σ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Iio.mp h.2]) (sq_nonneg _)
            · rfl
        have hs2 : (∑ i, if eigVal hA i ∈ σᶜ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Iio.mp h.2]) (sq_nonneg _)
            · rfl
        rw [hxm0, hym0, inner_zero_left, map_zero, mul_zero, sub_zero]
        exact ⟨by linarith, fun h => by rcases h with h | h <;> contradiction⟩
      · have hs1 : (∑ i, if eigVal hA i ∈ σ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Iio.mp h.2]) (sq_nonneg _)
            · rfl
        have hs2 : Δ * ‖ym‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σᶜ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [ym, Q_neg]
          rw [hnorm_sq_proj (σᶜ ∩ Iio μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σᶜ ∩ Iio μ
          · simp only [h, ↓reduceIte]
            have hle : Δ ≤ μ - eigVal hA i := by
              have := hΔ_le i; rw [abs_of_pos (by linarith [Set.mem_Iio.mp h.2])] at this; exact this
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · simp [h]
        have hym_pos : 0 < ‖ym‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hym0)
        rw [hxm0, inner_zero_left, map_zero, mul_zero, sub_zero]
        have hgt : 0 < Δ * ‖ym‖ ^ 2 := mul_pos hΔ_pos hym_pos
        exact ⟨by linarith, fun _ => by linarith⟩
    · by_cases hym0 : ym = 0
      · have hs2 : (∑ i, if eigVal hA i ∈ σᶜ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0) ≥ 0 :=
          Finset.sum_nonneg fun i _ => by
            split_ifs with h
            · exact mul_nonneg (by linarith [Set.mem_Iio.mp h.2]) (sq_nonneg _)
            · rfl
        have hs1 : Δ * ‖xm‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [xm, P_neg]
          rw [hnorm_sq_proj (σ ∩ Iio μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σ ∩ Iio μ
          · simp only [h, ↓reduceIte]
            have hle : Δ ≤ μ - eigVal hA i := by
              have := hΔ_le i; rw [abs_of_pos (by linarith [Set.mem_Iio.mp h.2])] at this; exact this
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          · simp [h]
        have hxm_pos : 0 < ‖xm‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxm0)
        rw [hym0, map_zero, inner_zero_right, map_zero, mul_zero, sub_zero]
        have hgt : 0 < Δ * ‖xm‖ ^ 2 := mul_pos hΔ_pos hxm_pos
        exact ⟨by linarith, fun _ => by linarith⟩
      · let S1 := Finset.univ.filter (fun i => eigVal hA i ∈ σ ∩ Iio μ)
        let S2 := Finset.univ.filter (fun i => eigVal hA i ∈ σᶜ ∩ Iio μ)
        have hS1_ne : S1.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ‖xm‖ ^ 2 = 0 := by
            dsimp only [xm, P_neg]
            rw [hnorm_sq_proj (σ ∩ Iio μ)]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases h : eigVal hA i ∈ σ ∩ Iio μ
            · exfalso; have : i ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩; rw [hemp] at this; exact Finset.notMem_empty i this
            · simp [h]
          exact hxm0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        have hS2_ne : S2.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ‖ym‖ ^ 2 = 0 := by
            dsimp only [ym, Q_neg]
            rw [hnorm_sq_proj (σᶜ ∩ Iio μ)]
            refine Finset.sum_eq_zero fun i _ => ?_
            by_cases h : eigVal hA i ∈ σᶜ ∩ Iio μ
            · exfalso; have : i ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩; rw [hemp] at this; exact Finset.notMem_empty i this
            · simp [h]
          exact hym0 (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
        obtain ⟨i1, hi1_mem, hi1_min⟩ := Finset.exists_min_image S1 (fun i => μ - eigVal hA i) hS1_ne
        obtain ⟨i2, hi2_mem, hi2_min⟩ := Finset.exists_min_image S2 (fun i => μ - eigVal hA i) hS2_ne
        set a : ℝ := μ - eigVal hA i1
        set b : ℝ := μ - eigVal hA i2
        have hi1_prop := (Finset.mem_filter.mp hi1_mem).2
        have hi2_prop := (Finset.mem_filter.mp hi2_mem).2
        have ha_ge : Δ ≤ a := by
          have := hΔ_le i1; rw [abs_of_pos (by linarith [Set.mem_Iio.mp hi1_prop.2])] at this; exact this
        have hb_ge : Δ ≤ b := by
          have := hΔ_le i2; rw [abs_of_pos (by linarith [Set.mem_Iio.mp hi2_prop.2])] at this; exact this
        have hab_sep : d ≤ |a - b| := by
          have heq : |a - b| = |eigVal hA i1 - eigVal hA i2| := by
            rw [abs_sub_comm a b]; congr 1; dsimp only [a, b]; ring
          rw [heq]; exact hgap i1 i2 hi1_prop.1 hi2_prop.1
        have hab_prod : ‖V‖ ^ 2 < a * b := by
          have hmin : Δ * (Δ + d) ≤ a * b := by
            rcases le_or_gt a b with hle | hgt
            · rw [abs_of_nonpos (by linarith)] at hab_sep
              have hb_ge2 : Δ + d ≤ b := by linarith
              nlinarith
            · rw [abs_of_pos (by linarith)] at hab_sep
              have ha_ge2 : Δ + d ≤ a := by linarith
              nlinarith
          linarith
        have hs1 : a * ‖xm‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [xm, P_neg]
          rw [hnorm_sq_proj (σ ∩ Iio μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σ ∩ Iio μ
          · simp only [h, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hi1_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (sq_nonneg _)
          · simp [h]
        have hs2 : b * ‖ym‖ ^ 2 ≤ ∑ i, if eigVal hA i ∈ σᶜ ∩ Iio μ then (μ - eigVal hA i) * ‖⟪eigBasis hA i, x⟫_ℂ‖ ^ 2 else 0 := by
          dsimp only [ym, Q_neg]
          rw [hnorm_sq_proj (σᶜ ∩ Iio μ), Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : eigVal hA i ∈ σᶜ ∩ Iio μ
          · simp only [h, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (hi2_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)) (sq_nonneg _)
          · simp [h]
        have hcs : 2 * RCLike.re ⟪xm, V ym⟫_ℂ ≤ 2 * ‖V‖ * ‖xm‖ * ‖ym‖ := by
          have h1 : |RCLike.re ⟪xm, V ym⟫_ℂ| ≤ ‖V‖ * ‖xm‖ * ‖ym‖ := by
            calc |RCLike.re ⟪xm, V ym⟫_ℂ| ≤ ‖⟪xm, V ym⟫_ℂ‖ := Complex.abs_re_le_norm _
              _ ≤ ‖xm‖ * ‖V ym‖ := norm_inner_le_norm _ _
              _ ≤ ‖xm‖ * (‖V‖ * ‖ym‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ = ‖V‖ * ‖xm‖ * ‖ym‖ := by ring
          linarith [(abs_le.mp h1).2]
        have hstrict : 0 < a * ‖xm‖ ^ 2 + b * ‖ym‖ ^ 2 - 2 * ‖V‖ * ‖xm‖ * ‖ym‖ := by
          have ha_pos : 0 < a := lt_of_lt_of_le hΔ_pos ha_ge
          have hxm_pos : 0 < ‖xm‖ := norm_pos_iff.mpr hxm0
          have hym_pos : 0 < ‖ym‖ := norm_pos_iff.mpr hym0
          have hmul_pos : 0 < (a * ‖xm‖ - ‖V‖ * ‖ym‖) ^ 2 + (a * b - ‖V‖ ^ 2) * ‖ym‖ ^ 2 := by
            have h2 : 0 < (a * b - ‖V‖ ^ 2) * ‖ym‖ ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hym_pos)
            linarith [sq_nonneg (a * ‖xm‖ - ‖V‖ * ‖ym‖)]
          have hid : a * (a * ‖xm‖ ^ 2 + b * ‖ym‖ ^ 2 - 2 * ‖V‖ * ‖xm‖ * ‖ym‖) =
              (a * ‖xm‖ - ‖V‖ * ‖ym‖) ^ 2 + (a * b - ‖V‖ ^ 2) * ‖ym‖ ^ 2 := by ring
          nlinarith
        exact ⟨by linarith, fun _ => by linarith⟩
  -- Since ‖x‖ = 1, at least one of xp, xm, yp, ym is nonzero, so the sum is strictly positive!
  have hsome : (xp ≠ 0 ∨ yp ≠ 0) ∨ (xm ≠ 0 ∨ ym ≠ 0) := by
    by_contra hall
    push Not at hall
    rw [hall.1.1, hall.1.2, hall.2.1, hall.2.2, add_zero, add_zero, add_zero] at hx_split
    rw [← hx_split, norm_zero] at hx1
    norm_num at hx1
  rw [hA_term, hV_term] at hzero_eq
  rcases hsome with h1 | h2
  · have := hpos_pair.2 h1; linarith [hneg_pair.1]
  · have := hneg_pair.2 h2; linarith [hpos_pair.1]

/-- **Corollary 5 (Off-Diagonal Threshold Improvement on `SP-02`)**:
Under the hypotheses of Theorem 4, if `V` is off-diagonal with respect to `P = E_A(σ)`
(`P V P = 0` and `(1 - P) V (1 - P) = 0`) and `‖V‖ < (3 - √2) / 2 * d ≈ 0.7928932 * d`,
then `‖P - Q‖ < 1`, with explicit two-regime geodesic angle bound:
* `arcsin ‖P - Q‖ ≤ π / 2 * (‖V‖ / d)` for `‖V‖ < d / 2`,
* `arcsin ‖P - Q‖ ≤ π / 4 + π / 2 * ((‖V‖ - d / 2) / ((2 - √2) * d))` for `d / 2 ≤ ‖V‖ < (3 - √2) / 2 * d`. -/
theorem off_diagonal_threshold {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ σ, ∀ j, eigVal hA j ∉ σ → d ≤ |s - eigVal hA j|)
    (hoff1 : spectralProj hA σ * V * spectralProj hA σ = 0)
    (hoff2 : (1 - spectralProj hA σ) * V * (1 - spectralProj hA σ) = 0)
    (hV_lt : ‖V‖ < (3 - Real.sqrt 2) / 2 * d) :
    let P := spectralProj hA σ
    let Q := spectralProj (hA.add hV) (openNbhd σ (d / 2))
    ‖P - Q‖ < 1 ∧
    Real.arcsin ‖P - Q‖ ≤
      if ‖V‖ ≤ d / 2 then π / 2 * (‖V‖ / d)
      else π / 4 + π / 2 * ((‖V‖ - d / 2) / ((2 - Real.sqrt 2) * d)) := by
  intro P Q
  have hP : IsOrthoProj P := spectralProj_isOrthoProj hA σ
  have hQ : IsOrthoProj Q := spectralProj_isOrthoProj (hA.add hV) _
  have hgap_eig : ∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j| :=
    fun i j hi hj => hgap _ hi j hj
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have h1 : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    have h1 : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [Real.sqrt_one] at h1
  -- Case 1: ‖V‖ < d / 2 (direct from Theorem 4!)
  by_cases hlt_half : ‖V‖ < d / 2
  · have ⟨hle, hlt⟩ := sharp_sp01_resolution hA hV hd hgap hlt_half
    have hlt1 : ‖P - Q‖ < 1 := by
      have : 1 / Real.sqrt 2 < 1 := (div_lt_one (by linarith)).mpr hsqrt2_gt1
      linarith
    have harcsin : Real.arcsin ‖P - Q‖ ≤ π / 2 * (‖V‖ / d) := by
      have harg_le : π / 2 * (‖V‖ / d) ≤ π / 2 := by
        have h1 : ‖V‖ / d ≤ 1 := by rw [div_le_one hd]; linarith
        nlinarith [Real.pi_pos]
      have harg_nn : 0 ≤ π / 2 * (‖V‖ / d) := by positivity
      calc Real.arcsin ‖P - Q‖ ≤ Real.arcsin (Real.sin (π / 2 * (‖V‖ / d))) := Real.arcsin_le_arcsin hle
        _ = π / 2 * (‖V‖ / d) := Real.arcsin_sin (by linarith [Real.pi_pos]) harg_le
    refine ⟨hlt1, ?_⟩
    rw [if_pos (le_of_lt hlt_half)]
    exact harcsin
  -- Case 2: d / 2 ≤ ‖V‖ < (3 - √2) / 2 * d (two-step Theorem 4 + proj_angle_triangle!)
  push Not at hlt_half
  have hV_pos : 0 < ‖V‖ := by linarith
  -- Core step bound valid for every intermediate radius r ∈ (0, d/2) with ‖V‖ - r < (2 - √2) / 2 * d!
  have hstep_r : ∀ r : ℝ, 0 < r → r < d / 2 → ‖V‖ - r < (2 - Real.sqrt 2) / 2 * d →
      Real.arcsin ‖P - Q‖ ≤ π / 2 * (r / d) + π / 2 * ((‖V‖ - r) / ((2 - Real.sqrt 2) * d)) ∧
      π / 2 * (r / d) + π / 2 * ((‖V‖ - r) / ((2 - Real.sqrt 2) * d)) < π / 2 := by
    intro r hr0 hr_lt hr_rem
    set s : ℝ := r / ‖V‖
    have hs0 : 0 < s := div_pos hr0 hV_pos
    have hs1 : s < 1 := (div_lt_one hV_pos).mpr (lt_of_lt_of_le hr_lt hlt_half)
    let V₁ : H →L[ℂ] H := (s : ℂ) • V
    let V₂ : H →L[ℂ] H := ((1 - s : ℝ) : ℂ) • V
    let H₁ : H →L[ℂ] H := A + V₁
    have hV₁_sa : IsSelfAdjointCLM V₁ := hV.real_smul s
    have hV₂_sa : IsSelfAdjointCLM V₂ := hV.real_smul (1 - s)
    have hH₁_sa : IsSelfAdjointCLM H₁ := hA.add hV₁_sa
    have hH₁_add : H₁ + V₂ = A + V := by
      simp only [H₁, V₁, V₂]
      rw [add_assoc, ← add_smul, ← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, one_smul]
    have hV₁_norm : ‖V₁‖ = r := by
      simp only [V₁, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, s]
      exact div_mul_cancel₀ r (ne_of_gt hV_pos)
    have hV₂_norm : ‖V₂‖ = ‖V‖ - r := by
      simp only [V₂, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - s), s]
      field_simp [ne_of_gt hV_pos]
    -- Step 1: Theorem 4 from A to H₁!
    set Q₁ := spectralProj hH₁_sa (openNbhd σ (d / 2))
    have hQ₁ : IsOrthoProj Q₁ := spectralProj_isOrthoProj hH₁_sa _
    have hthm4_1 := (sharp_sp01_resolution hA hV₁_sa hd hgap (by rw [hV₁_norm]; exact hr_lt)).1
    rw [hV₁_norm] at hthm4_1
    have harc1 : Real.arcsin ‖P - Q₁‖ ≤ π / 2 * (r / d) := by
      have harg_nn : 0 ≤ π / 2 * (r / d) := by positivity
      have harg_le : π / 2 * (r / d) ≤ π / 2 := by
        have : r / d ≤ 1 := by rw [div_le_one hd]; linarith
        nlinarith [Real.pi_pos]
      calc Real.arcsin ‖P - Q₁‖ ≤ Real.arcsin (Real.sin (π / 2 * (r / d))) := Real.arcsin_le_arcsin hthm4_1
        _ = π / 2 * (r / d) := Real.arcsin_sin (by linarith [Real.pi_pos]) harg_le
    -- Off-diagonal spectral localization of H₁: gap d_r = 2d - √(d^2 + 4 r^2) > (2 - √2) d!
    set δ_r : ℝ := (Real.sqrt (d ^ 2 + 4 * r ^ 2) - d) / 2
    set d_r : ℝ := 2 * d - Real.sqrt (d ^ 2 + 4 * r ^ 2)
    have hsqrt_lt : Real.sqrt (d ^ 2 + 4 * r ^ 2) < Real.sqrt 2 * d := by
      have h1 : d ^ 2 + 4 * r ^ 2 < 2 * d ^ 2 := by nlinarith
      have h2 : Real.sqrt (d ^ 2 + 4 * r ^ 2) < Real.sqrt (2 * d ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) h1
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (le_of_lt hd)] at h2
      exact h2
    have hδ_r_lt : δ_r < (Real.sqrt 2 - 1) / 2 * d := by simp only [δ_r]; linarith
    have hd_r_gt : (2 - Real.sqrt 2) * d < d_r := by simp only [d_r]; linarith
    have hd_r_pos : 0 < d_r := by
      have : 0 < (2 - Real.sqrt 2) * d := mul_pos (by linarith) hd
      linarith
    have hsum_dr : δ_r + d_r / 2 = d / 2 := by simp only [δ_r, d_r]; ring
    have hV₁_off1 : P * V₁ * P = 0 := by
      dsimp only [V₁, P]; rw [mul_smul_comm, smul_mul_assoc, hoff1, smul_zero]
    have hV₁_off2 : (1 - P) * V₁ * (1 - P) = 0 := by
      dsimp only [V₁, P]; rw [mul_smul_comm, smul_mul_assoc, hoff2, smul_zero]
    have hloc1 : ∀ k, ∃ i, |eigVal hH₁_sa k - eigVal hA i| ≤ δ_r := fun k => by
      have h := off_diagonal_spectral_localization hA hV₁_sa hd hgap_eig hV₁_off1 hV₁_off2 k
      rwa [hV₁_norm] at h
    -- Define σ₁ := {eigVal hH₁_sa k | eigVal hH₁_sa k ∈ openNbhd σ (d/2)}
    let σ₁ : Set ℝ := {lam : ℝ | ∃ k, eigVal hH₁_sa k = lam ∧ eigVal hH₁_sa k ∈ openNbhd σ (d / 2)}
    have hQ₁_eq : Q₁ = spectralProj hH₁_sa σ₁ := by
      apply spectralProj_eq_of_eig_iff hH₁_sa
      intro k
      constructor
      · intro hk; exact ⟨k, rfl, hk⟩
      · rintro ⟨k', heq, hk'⟩; rwa [← heq]
    have hσ₁_loc : ∀ k, (eigVal hH₁_sa k ∈ σ₁ → ∃ i, eigVal hA i ∈ σ ∧ |eigVal hH₁_sa k - eigVal hA i| ≤ δ_r) ∧
        (eigVal hH₁_sa k ∉ σ₁ → ∃ i, eigVal hA i ∉ σ ∧ |eigVal hH₁_sa k - eigVal hA i| ≤ δ_r) := by
      intro k
      obtain ⟨i, hi⟩ := hloc1 k
      have hδ_lt_half : δ_r < d / 2 := by nlinarith
      constructor
      · rintro ⟨k', heq, ⟨s, hsσ, hs_lt⟩⟩
        rw [heq] at hs_lt
        by_cases hiσ : eigVal hA i ∈ σ
        · exact ⟨i, hiσ, hi⟩
        · exfalso
          have hd_le := hgap s hsσ i hiσ
          have htri : |s - eigVal hA i| ≤ |eigVal hH₁_sa k - s| + |eigVal hH₁_sa k - eigVal hA i| := by
            rw [abs_sub_comm (eigVal hH₁_sa k) s]
            exact abs_sub_le s (eigVal hH₁_sa k) (eigVal hA i)
          linarith
      · intro hnot
        by_cases hiσ : eigVal hA i ∈ σ
        · exfalso; apply hnot
          exact ⟨k, rfl, ⟨eigVal hA i, hiσ, lt_of_le_of_lt hi hδ_lt_half⟩⟩
        · exact ⟨i, hiσ, hi⟩
    have hgap1 : ∀ s₁ ∈ σ₁, ∀ k₂, eigVal hH₁_sa k₂ ∉ σ₁ → d_r ≤ |s₁ - eigVal hH₁_sa k₂| := by
      rintro s₁ ⟨k₁, rfl, hk₁⟩ k₂ hk₂
      obtain ⟨i₁, hi₁σ, hi₁⟩ := (hσ₁_loc k₁).1 ⟨k₁, rfl, hk₁⟩
      obtain ⟨i₂, hi₂σ, hi₂⟩ := (hσ₁_loc k₂).2 hk₂
      have hd_le := hgap_eig i₁ i₂ hi₁σ hi₂σ
      have htri : |eigVal hA i₁ - eigVal hA i₂| ≤
          |eigVal hH₁_sa k₁ - eigVal hA i₁| + |eigVal hH₁_sa k₁ - eigVal hH₁_sa k₂| + |eigVal hH₁_sa k₂ - eigVal hA i₂| := by
        calc |eigVal hA i₁ - eigVal hA i₂|
            = |(eigVal hA i₁ - eigVal hH₁_sa k₁) + ((eigVal hH₁_sa k₁ - eigVal hH₁_sa k₂) + (eigVal hH₁_sa k₂ - eigVal hA i₂))| := by ring_nf
          _ ≤ |eigVal hA i₁ - eigVal hH₁_sa k₁| + |(eigVal hH₁_sa k₁ - eigVal hH₁_sa k₂) + (eigVal hH₁_sa k₂ - eigVal hA i₂)| := abs_add_le _ _
          _ ≤ |eigVal hA i₁ - eigVal hH₁_sa k₁| + (|eigVal hH₁_sa k₁ - eigVal hH₁_sa k₂| + |eigVal hH₁_sa k₂ - eigVal hA i₂|) :=
              add_le_add le_rfl (abs_add_le _ _)
          _ = |eigVal hH₁_sa k₁ - eigVal hA i₁| + |eigVal hH₁_sa k₁ - eigVal hH₁_sa k₂| + |eigVal hH₁_sa k₂ - eigVal hA i₂| := by
              rw [abs_sub_comm (eigVal hA i₁)]; ring
      have hd_eq : d_r = d - 2 * δ_r := by simp only [d_r, δ_r]; ring
      linarith
    -- Step 2: Theorem 4 from H₁ to H₁ + V₂ = A + V!
    have hV₂_lt : ‖V₂‖ < d_r / 2 := by rw [hV₂_norm]; linarith
    have hthm4_2 := (sharp_sp01_resolution hH₁_sa hV₂_sa hd_r_pos hgap1 hV₂_lt).1
    rw [← hQ₁_eq, hV₂_norm] at hthm4_2
    -- Identify spectralProj (hH₁_sa.add hV₂_sa) (openNbhd σ₁ (d_r / 2)) = Q!
    have hQ2_eq : spectralProj (hH₁_sa.add hV₂_sa) (openNbhd σ₁ (d_r / 2)) = Q := by
      have hstep_eq : spectralProj (hH₁_sa.add hV₂_sa) (openNbhd σ₁ (d_r / 2)) =
          spectralProj (hH₁_sa.add hV₂_sa) (openNbhd σ (d / 2)) := by
        apply spectralProj_eq_of_eig_iff (hH₁_sa.add hV₂_sa)
        intro m
        obtain ⟨k, hk⟩ := weyl_eigVal_localization hH₁_sa hV₂_sa m
        rw [hV₂_norm] at hk
        constructor
        · rintro ⟨s₁, ⟨k₁, rfl, hk₁⟩, hs₁_lt⟩
          obtain ⟨i₁, hi₁σ, hi₁⟩ := (hσ₁_loc k₁).1 ⟨k₁, rfl, hk₁⟩
          refine ⟨eigVal hA i₁, hi₁σ, ?_⟩
          have htri := abs_sub_le (eigVal (hH₁_sa.add hV₂_sa) m) (eigVal hH₁_sa k₁) (eigVal hA i₁)
          linarith
        · rintro ⟨s, hsσ, hs_lt⟩
          by_cases hkσ₁ : eigVal hH₁_sa k ∈ σ₁
          · exact ⟨eigVal hH₁_sa k, hkσ₁, lt_of_le_of_lt hk (by linarith)⟩
          · exfalso
            obtain ⟨i, hiσ, hi⟩ := (hσ₁_loc k).2 hkσ₁
            have hd_le := hgap s hsσ i hiσ
            have htri : |s - eigVal hA i| ≤
                |eigVal (hH₁_sa.add hV₂_sa) m - s| + |eigVal (hH₁_sa.add hV₂_sa) m - eigVal hH₁_sa k| + |eigVal hH₁_sa k - eigVal hA i| := by
              calc |s - eigVal hA i|
                  = |(s - eigVal (hH₁_sa.add hV₂_sa) m) + ((eigVal (hH₁_sa.add hV₂_sa) m - eigVal hH₁_sa k) + (eigVal hH₁_sa k - eigVal hA i))| := by ring_nf
                _ ≤ |s - eigVal (hH₁_sa.add hV₂_sa) m| + |(eigVal (hH₁_sa.add hV₂_sa) m - eigVal hH₁_sa k) + (eigVal hH₁_sa k - eigVal hA i)| := abs_add_le _ _
                _ ≤ |s - eigVal (hH₁_sa.add hV₂_sa) m| + (|eigVal (hH₁_sa.add hV₂_sa) m - eigVal hH₁_sa k| + |eigVal hH₁_sa k - eigVal hA i|) :=
                    add_le_add le_rfl (abs_add_le _ _)
                _ = |eigVal (hH₁_sa.add hV₂_sa) m - s| + |eigVal (hH₁_sa.add hV₂_sa) m - eigVal hH₁_sa k| + |eigVal hH₁_sa k - eigVal hA i| := by
                    rw [abs_sub_comm s]; ring
            linarith
      rw [hstep_eq]
      exact spectralProj_congr_op (hH₁_sa.add hV₂_sa) (hA.add hV) hH₁_add _
    rw [hQ2_eq] at hthm4_2
    have hrem_nn : 0 ≤ ‖V‖ - r := by linarith
    have harc2 : Real.arcsin ‖Q₁ - Q‖ ≤ π / 2 * ((‖V‖ - r) / ((2 - Real.sqrt 2) * d)) := by
      have harg_nn : 0 ≤ π / 2 * ((‖V‖ - r) / d_r) := by positivity
      have harg_le : π / 2 * ((‖V‖ - r) / d_r) ≤ π / 2 := by
        have : (‖V‖ - r) / d_r ≤ 1 := by rw [div_le_one hd_r_pos]; linarith
        nlinarith [Real.pi_pos]
      have h1 : Real.arcsin ‖Q₁ - Q‖ ≤ π / 2 * ((‖V‖ - r) / d_r) := by
        calc Real.arcsin ‖Q₁ - Q‖ ≤ Real.arcsin (Real.sin (π / 2 * ((‖V‖ - r) / d_r))) :=
              Real.arcsin_le_arcsin hthm4_2
          _ = π / 2 * ((‖V‖ - r) / d_r) :=
              Real.arcsin_sin (by linarith [Real.pi_pos]) harg_le
      have hdiv_le : (‖V‖ - r) / d_r ≤ (‖V‖ - r) / ((2 - Real.sqrt 2) * d) :=
        div_le_div_of_nonneg_left hrem_nn (mul_pos (by linarith) hd) (le_of_lt hd_r_gt)
      have hpi0 : (0 : ℝ) ≤ π / 2 := by positivity
      nlinarith
    have hsum_lt : π / 2 * (r / d) + π / 2 * ((‖V‖ - r) / ((2 - Real.sqrt 2) * d)) < π / 2 := by
      have h1 : r / d < 1 / 2 := by rw [div_lt_iff₀ hd]; linarith
      have h2 : (‖V‖ - r) / ((2 - Real.sqrt 2) * d) < 1 / 2 := by
        rw [div_lt_iff₀ (mul_pos (by linarith) hd)]; linarith
      nlinarith [Real.pi_pos]
    have htri := proj_angle_triangle hP hQ₁ hQ (by linarith)
    exact ⟨by linarith, hsum_lt⟩
  -- Pick r = d / 2 - ε / 2 where ε = (3 - √2)/2 * d - ‖V‖ > 0 to prove ‖P - Q‖ < 1!
  set ε : ℝ := (3 - Real.sqrt 2) / 2 * d - ‖V‖
  have hε_pos : 0 < ε := by simp only [ε]; linarith
  have hε_lt : ε < d := by simp only [ε]; nlinarith
  have hlt1 : ‖P - Q‖ < 1 := by
    set r₀ : ℝ := d / 2 - ε / 2
    have hr₀_pos : 0 < r₀ := by simp only [r₀]; linarith
    have hr₀_lt : r₀ < d / 2 := by simp only [r₀]; linarith
    have hr₀_rem : ‖V‖ - r₀ < (2 - Real.sqrt 2) / 2 * d := by simp only [r₀, ε]; linarith
    have ⟨hle, hlt_pi2⟩ := hstep_r r₀ hr₀_pos hr₀_lt hr₀_rem
    have harc_lt : Real.arcsin ‖P - Q‖ < π / 2 := lt_of_le_of_lt hle hlt_pi2
    by_contra hge1
    push Not at hge1
    have hle1 : ‖P - Q‖ ≤ 1 := hP.norm_sub_le_one hQ
    have heq1 : ‖P - Q‖ = 1 := le_antisymm hle1 hge1
    rw [heq1, Real.arcsin_one] at harc_lt
    exact lt_irrefl _ harc_lt
  -- Send r_n = d / 2 - ε / (n + 2) → d / 2 to obtain the exact explicit angle bound!
  have harc_bound : Real.arcsin ‖P - Q‖ ≤ π / 4 + π / 2 * ((‖V‖ - d / 2) / ((2 - Real.sqrt 2) * d)) := by
    let rn : ℕ → ℝ := fun n => d / 2 - ε / ((n : ℝ) + 2)
    have hrn_tend : Tendsto rn atTop (𝓝 (d / 2)) := by
      have h0 : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have heq : (fun n : ℕ => ε / ((n : ℝ) + 2)) = fun n : ℕ => ε * ((n : ℝ) + 2)⁻¹ := by
          ext n; rw [div_eq_mul_inv]
        rw [heq]; simpa using h1.const_mul ε
      simpa [rn] using tendsto_const_nhds.sub h0
    have hrhs_tend : Tendsto (fun n : ℕ => π / 2 * (rn n / d) + π / 2 * ((‖V‖ - rn n) / ((2 - Real.sqrt 2) * d)))
        atTop (𝓝 (π / 4 + π / 2 * ((‖V‖ - d / 2) / ((2 - Real.sqrt 2) * d)))) := by
      have h1 : Tendsto (fun n : ℕ => π / 2 * (rn n / d)) atTop (𝓝 (π / 4)) := by
        have := (hrn_tend.div_const d).const_mul (π / 2)
        have hlim : π / 2 * (d / 2 / d) = π / 4 := by field_simp [ne_of_gt hd]; ring
        rwa [hlim] at this
      have h2 : Tendsto (fun n : ℕ => π / 2 * ((‖V‖ - rn n) / ((2 - Real.sqrt 2) * d)))
          atTop (𝓝 (π / 2 * ((‖V‖ - d / 2) / ((2 - Real.sqrt 2) * d)))) :=
        ((tendsto_const_nhds.sub hrn_tend).div_const ((2 - Real.sqrt 2) * d)).const_mul (π / 2)
      exact h1.add h2
    have hle_all : ∀ n : ℕ, Real.arcsin ‖P - Q‖ ≤
        π / 2 * (rn n / d) + π / 2 * ((‖V‖ - rn n) / ((2 - Real.sqrt 2) * d)) := by
      intro n
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_le : ε / ((n : ℝ) + 2) ≤ ε / 2 :=
        div_le_div_of_nonneg_left (le_of_lt hε_pos) zero_lt_two hn2
      have hrn_pos : 0 < rn n := by simp only [rn]; linarith
      have hrn_lt : rn n < d / 2 := by
        have hpos : 0 < ε / ((n : ℝ) + 2) := div_pos hε_pos (by linarith)
        simp only [rn]; linarith
      have hrn_rem : ‖V‖ - rn n < (2 - Real.sqrt 2) / 2 * d := by
        have hle_rem : ‖V‖ - rn n ≤ ‖V‖ - (d / 2 - ε / 2) := by simp only [rn]; linarith
        simp only [ε] at hle_rem
        linarith
      exact (hstep_r (rn n) hrn_pos hrn_lt hrn_rem).1
    exact ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall hle_all)
  refine ⟨hlt1, ?_⟩
  split_ifs with hle_half
  · have heq : ‖V‖ = d / 2 := le_antisymm hle_half hlt_half
    rw [heq, sub_self, zero_div, mul_zero, add_zero] at harc_bound
    have hpi4 : π / 2 * (d / 2 / d) = π / 4 := by field_simp [ne_of_gt hd]; ring
    rwa [heq, hpi4]
  · exact harc_bound

end SpectralCalculus

end NonlinearBohrFavard

end
