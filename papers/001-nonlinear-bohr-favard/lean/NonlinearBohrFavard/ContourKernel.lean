module

public import NonlinearBohrFavard.KernelPositivity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Contour Shift, Decay, and Nonnegativity of the Dual Kernel Moments `I_k(u)`

This module constructs the bandlimited test kernel
`nu c t = (1 / (2 π)) ∫ x in (-1)..1, (F c x).re * cos(t x)`
and proves from first principles:

1. Uniform linear growth `‖F c (x + i y)‖ ≤ M (1 + y)` on `[-1, 1] × [0, ∞)` and
   `‖F c (1 + i y)‖ ≤ M₁ y` on the right boundary ray `y ≥ 0`.
2. **Contour Shift Theorem** (`nu_eq_contour`): via `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`,
   `nu c t = (1 / π) ∫ y in Ioi 0, Im(F c (1 + i y) * exp(i t)) * exp(-t y)` for all `t > 0`.
3. `O(1/t^2)` decay and global integrability `Integrable (nu c) volume`.
4. Exact boundary moments `I_k c 0 0 = (1/2) cos(π c / 2)` and `I_k c k 0 = 0` (`k ≥ 1`)
   via compact-rectangle Fubini.
5. **Nonnegativity** (`I_k_nonneg`): `0 ≤ I_k c k u` for all `k : ℕ` and `u ∈ [0, π]`,
   derived from `h_y_pos` and Fubini on `[kπ + u, (k+1)π] × (0, ∞)`.
-/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real

namespace NonlinearBohrFavard

/-- The real, even bandlimited kernel `ν_c(t) = (1/(2π)) ∫_{-1}^1 F_c(x) cos(t x) dx`. -/
def nu (c t : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ x in (-1 : ℝ)..1, (F c (x : ℂ)).re * Real.cos (t * x)

/-- Moment tail `I_k(u) = (-1)^k ∫_{kπ + u}^{(k+1)π} cos(πc/2 - c(s - kπ)) ν_c(s) ds`. -/
def I_k (c : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ k *
    ∫ s in ((k : ℝ) * π + u)..(((k + 1 : ℕ) : ℝ) * π),
      Real.cos (π * c / 2 - c * (s - (k : ℝ) * π)) * nu c s

/-- Reusable compact-rectangle Fubini helper for continuous functions on `[a, b] × [c, d]`. -/
lemma intervalIntegral_swap_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {H : ℝ → ℝ → E}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, H x y) = ∫ y in c..d, ∫ x in a..b, H x y := by
  have hint : IntegrableOn (Function.uncurry H) (Ioc a b ×ˢ Ioc c d) (volume.prod volume) :=
    (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint' : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rwa [Measure.prod_restrict]
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_integral_swap hint'

lemma F_real_im_zero (c x : ℝ) : (F c (x : ℂ)).im = 0 := by
  have h := F_conj c (x : ℂ)
  rw [Complex.conj_ofReal] at h
  have him := congrArg Complex.im h
  rw [Complex.conj_im] at him
  linarith

lemma F_ofReal_eq_re (c x : ℝ) : F c (x : ℂ) = ((F c (x : ℂ)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [F_real_im_zero]

lemma F_re_even (c x : ℝ) : (F c ((-x : ℝ) : ℂ)).re = (F c (x : ℂ)).re := by
  rw [Complex.ofReal_neg, F_even]

lemma continuousOn_F_half_strip {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ContinuousOn (F c) {z : ℂ | -1 ≤ z.re ∧ z.re ≤ 1 ∧ 0 ≤ z.im} := by
  intro z hz
  exact (differentiableAt_F_half_strip hc0 hc1 hz.1 hz.2.1 hz.2.2).continuousAt.continuousWithinAt

lemma continuousOn_F_real {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ContinuousOn (fun x : ℝ => (F c (x : ℂ)).re) (Icc (-1) 1) := by
  have h1 : ContinuousOn (fun x : ℝ => F c (x : ℂ)) (Icc (-1) 1) := by
    refine (continuousOn_F_half_strip hc0 hc1).comp Complex.continuous_ofReal.continuousOn ?_
    intro x hx; exact ⟨hx.1, hx.2, le_rfl⟩
  exact Complex.continuous_re.comp_continuousOn h1

/-- Complex Fourier integral representation of `nu c t`. -/
lemma nu_eq_complex_integral {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (t : ℝ) :
    (nu c t : ℂ) = (1 / (2 * (π : ℂ))) * ∫ x in (-1 : ℝ)..1, F c (x : ℂ) * Complex.exp (I * t * x) := by
  have hcontF : ContinuousOn (fun x : ℝ => (F c (x : ℂ)).re) (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact continuousOn_F_real hc0 hc1
  have hodd : ∫ x in (-1 : ℝ)..1, (F c (x : ℂ)).re * Real.sin (t * x) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => (F c (x : ℂ)).re * Real.sin (t * x)) (a := -1) (b := 1)
    simp only [neg_neg] at hcomp
    have hneg : ∀ x : ℝ, (F c ((-x : ℝ) : ℂ)).re * Real.sin (t * (-x)) =
        -((F c (x : ℂ)).re * Real.sin (t * x)) := fun x => by
      rw [F_re_even, mul_neg, Real.sin_neg, mul_neg]
    have h1 : ∫ x in (-1 : ℝ)..1, (F c ((-x : ℝ) : ℂ)).re * Real.sin (t * (-x)) =
        -(∫ x in (-1 : ℝ)..1, (F c (x : ℂ)).re * Real.sin (t * x)) := by
      simp_rw [hneg]; exact intervalIntegral.integral_neg
    have hEq := hcomp.symm.trans h1
    linarith
  have hsplit : ∀ x : ℝ, F c (x : ℂ) * Complex.exp (I * t * x) =
      ((F c (x : ℂ)).re * Real.cos (t * x) : ℝ) +
        I * ((F c (x : ℂ)).re * Real.sin (t * x) : ℝ) := by
    intro x
    conv_lhs => rw [F_ofReal_eq_re c x]
    have hexp : Complex.exp (I * (t : ℂ) * (x : ℂ)) =
        (Real.cos (t * x) : ℂ) + I * (Real.sin (t * x) : ℂ) := by
      have harg : I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul]
    ring
  simp_rw [hsplit]
  have hint1 : IntervalIntegrable (fun x : ℝ => (((F c (x : ℂ)).re * Real.cos (t * x) : ℝ) : ℂ))
      volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    exact Complex.continuous_ofReal.comp_continuousOn
      (hcontF.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
  have hint2 : IntervalIntegrable (fun x : ℝ => I * (((F c (x : ℂ)).re * Real.sin (t * x) : ℝ) : ℂ))
      volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hcontF.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn))
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd,
    Complex.ofReal_zero, mul_zero, add_zero]
  unfold nu
  push_cast
  ring

lemma nu_even (c t : ℝ) : nu c (-t) = nu c t := by
  dsimp only [nu]
  exact congrArg ((1 / (2 * π)) * ·)
    (intervalIntegral.integral_congr fun x _ => by rw [neg_mul, Real.cos_neg])

/-- `nu c` is globally Lipschitz, hence continuous. -/
lemma continuous_nu {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : Continuous (nu c) := by
  have hcontF : ContinuousOn (fun x : ℝ => (F c (x : ℂ)).re) (Icc (-1) 1) :=
    continuousOn_F_real hc0 hc1
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontF
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨by norm_num, by norm_num⟩)
  have hlip : LipschitzWith (Real.toNNReal (B / π)) (nu c) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg hB0 (le_of_lt Real.pi_pos))]
    unfold nu
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    have hint1 : IntervalIntegrable (fun x : ℝ => (F c (x : ℂ)).re * Real.cos (t₁ * x)) volume (-1) 1 :=
      ((hcontF.mono (by rw [uIcc_of_le (by norm_num)])).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
    have hint2 : IntervalIntegrable (fun x : ℝ => (F c (x : ℂ)).re * Real.cos (t₂ * x)) volume (-1) 1 :=
      ((hcontF.mono (by rw [uIcc_of_le (by norm_num)])).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
      (C := B * |t₁ - t₂|)
      (f := fun x : ℝ => (F c (x : ℂ)).re * Real.cos (t₁ * x) - (F c (x : ℂ)).re * Real.cos (t₂ * x))
    have hbound : |∫ x in (-1 : ℝ)..1,
        ((F c (x : ℂ)).re * Real.cos (t₁ * x) - (F c (x : ℂ)).re * Real.cos (t₂ * x))| ≤
        B * |t₁ - t₂| * |(1 : ℝ) - (-1)| := by
      rw [← Real.norm_eq_abs]
      apply hle
      intro x hx
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      have hFx : |(F c (x : ℂ)).re| ≤ B := by
        simpa [Real.norm_eq_abs] using hB x ⟨le_of_lt hx.1, hx.2⟩
      have hcos : |Real.cos (t₁ * x) - Real.cos (t₂ * x)| ≤ |t₁ - t₂| := by
        have h1 := Real.lipschitzWith_cos.dist_le_mul (t₁ * x) (t₂ * x)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← sub_mul, abs_mul] at h1
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨le_of_lt hx.1, hx.2⟩
        calc |Real.cos (t₁ * x) - Real.cos (t₂ * x)| ≤ |t₁ - t₂| * |x| := h1
          _ ≤ |t₁ - t₂| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
          _ = |t₁ - t₂| := mul_one _
      exact mul_le_mul hFx hcos (abs_nonneg _) hB0
    have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [h2] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
    have hsimp : 1 / (2 * π) * (B * |t₁ - t₂| * 2) = B / π * |t₁ - t₂| := by
      field_simp [ne_of_gt Real.pi_pos]
    linarith
  exact hlip.continuous

/-! ### Uniform linear growth bounds on `F c` in the closed half-strip -/

/-- Exact formula `F c z = (π/2) * (z^2 - c^2) / (z * tan(π z / 2) - α(c))` in the upper half-strip. -/
lemma F_eq_tan_form {c x y : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy : 0 < y) :
    let z : ℂ := x + I * y
    F c z = ((π / 2 : ℝ) : ℂ) * (z ^ 2 - (c : ℂ) ^ 2) /
      (z * Complex.tan ((π : ℂ) * z / 2) - (alpha c : ℂ)) := by
  intro z
  have hchi_ne : chiHat c z ≠ 0 :=
    chiHat_ne_zero_half_strip hc0 hc1 (by simp [z, hx1]) (by simp [z, hx2]) (by simp [z, le_of_lt hy])
  have hcos_ne : Complex.cos ((π : ℂ) * z / 2) ≠ 0 := by
    have harg : (π : ℂ) * z / 2 = ((π * x / 2 : ℝ) : ℂ) + ((π * y / 2 : ℝ) : ℂ) * I := by
      simp only [z]; push_cast; ring
    rw [harg]
    exact cos_add_mul_I_ne_zero (by positivity)
  have hD_ne : z * Complex.tan ((π : ℂ) * z / 2) - (alpha c : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (z_mul_tan_ne_alpha hc0 hc1 hx1 hx2 hy)
  have hcosc : (Real.cos (π * c / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (cos_pi_mul_div_two_pos hc0 hc1))
  have hD_mul : Complex.cos ((π : ℂ) * z / 2) * (Real.cos (π * c / 2) : ℂ) *
      (z * Complex.tan ((π : ℂ) * z / 2) - (alpha c : ℂ)) =
      z * Complex.sin ((π : ℂ) * z / 2) * (Real.cos (π * c / 2) : ℂ) -
        (c : ℂ) * Complex.cos ((π : ℂ) * z / 2) * (Real.sin (π * c / 2) : ℂ) := by
    rw [Complex.tan_eq_sin_div_cos, alpha, Real.tan_eq_sin_div_cos, Complex.ofReal_mul,
      Complex.ofReal_div]
    field_simp [hcos_ne, hcosc]
  have hrel : (z ^ 2 - (c : ℂ) ^ 2) * chiHat c z =
      2 * (Real.cos (π * c / 2) : ℂ) * Complex.cos ((π : ℂ) * z / 2) *
        (z * Complex.tan ((π : ℂ) * z / 2) - (alpha c : ℂ)) := by
    rw [mul_chiHat_eq c z]
    linear_combination -2 * hD_mul
  unfold F
  rw [div_eq_div_iff hchi_ne hD_ne, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination -((π : ℂ) / 2) * hrel

/-- Uniform linear bound `‖F c (x + i y)‖ ≤ 4 π y` for `x ∈ [-1, 1]` and `y ≥ 2`. -/
lemma norm_F_le_four_pi_mul {c x y : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy : 2 ≤ y) :
    ‖F c (x + I * y)‖ ≤ 4 * π * y := by
  have hy0 : 0 < y := by linarith
  rw [F_eq_tan_form hc0 hc1 hx1 hx2 hy0]
  set z : ℂ := x + I * y
  set D : ℂ := z * Complex.tan ((π : ℂ) * z / 2) - (alpha c : ℂ)
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hexp_ge : (8 : ℝ) ≤ Real.exp (π * y) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (3 : ℝ) ≤ π * y := by nlinarith
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      _ = Real.exp 3 := by rw [← Real.exp_natCast_mul]; norm_num
      _ ≤ Real.exp (π * y) := Real.exp_le_exp.mpr h2
  have hexp_neg : Real.exp (-(π * y)) ≤ 1 / 8 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by positivity) (by linarith)
  have hcosh_ge : (4 : ℝ) ≤ Real.cosh (π * y) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(π * y))]
  have hsinh_ge : (3 / 4 : ℝ) * Real.cosh (π * y) ≤ Real.sinh (π * y) := by
    rw [Real.sinh_eq, Real.cosh_eq]; linarith
  have hden_pos : 0 < Real.cos (π * x) + Real.cosh (π * y) := by
    linarith [Real.neg_one_le_cos (π * x)]
  have hden_le : Real.cos (π * x) + Real.cosh (π * y) ≤ (3 / 2 : ℝ) * Real.cosh (π * y) := by
    linarith [Real.cos_le_one (π * x)]
  have hden_ge : (3 : ℝ) ≤ Real.cos (π * x) + Real.cosh (π * y) := by
    linarith [Real.neg_one_le_cos (π * x)]
  have hreD : D.re = (x * Real.sin (π * x) - y * Real.sinh (π * y)) /
      (Real.cos (π * x) + Real.cosh (π * y)) - alpha c := by
    simp only [D, z, Complex.sub_re, Complex.ofReal_re]
    rw [complex_tan_formula x y hy0, mul_div_assoc', Complex.div_ofReal_re]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    ring
  have hxsin : x * Real.sin (π * x) ≤ 1 := by
    calc x * Real.sin (π * x) ≤ |x * Real.sin (π * x)| := le_abs_self _
      _ = |x| * |Real.sin (π * x)| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (abs_le.mpr ⟨hx1, hx2⟩) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hterm1 : x * Real.sin (π * x) / (Real.cos (π * x) + Real.cosh (π * y)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hterm2 : y / 2 ≤ y * Real.sinh (π * y) / (Real.cos (π * x) + Real.cosh (π * y)) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
    have h1 : y * (Real.cos (π * x) + Real.cosh (π * y)) ≤ y * ((3 / 2) * Real.cosh (π * y)) :=
      mul_le_mul_of_nonneg_left hden_le (le_of_lt hy0)
    have h2 : y * ((3 / 4) * Real.cosh (π * y)) ≤ y * Real.sinh (π * y) :=
      mul_le_mul_of_nonneg_left hsinh_ge (le_of_lt hy0)
    linarith
  have hD_re_le : D.re ≤ -(y / 4) := by
    rw [hreD, sub_div]
    have hα := alpha_pos hc0 hc1
    linarith
  have hD_norm : y / 4 ≤ ‖D‖ := by
    calc y / 4 ≤ -D.re := by linarith
      _ ≤ |D.re| := neg_le_abs _
      _ ≤ ‖D‖ := Complex.abs_re_le_norm D
  have hnum_norm : ‖z ^ 2 - (c : ℂ) ^ 2‖ ≤ 2 * y ^ 2 := by
    have hz_sq : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [z, Complex.normSq_apply, sq]
    calc ‖z ^ 2 - (c : ℂ) ^ 2‖ ≤ ‖z ^ 2‖ + ‖(c : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = ‖z‖ ^ 2 + c ^ 2 := by
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = x ^ 2 + y ^ 2 + c ^ 2 := by rw [hz_sq]
      _ ≤ 1 + y ^ 2 + 1 := by nlinarith [sq_nonneg x, sq_nonneg c]
      _ ≤ 2 * y ^ 2 := by nlinarith
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hdiv : (π / 2) * ‖z ^ 2 - (c : ℂ) ^ 2‖ / ‖D‖ ≤ (π / 2) * (2 * y ^ 2) / (y / 4) := by
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_norm (by positivity))
      (by positivity) hD_norm
  have hsimp : (π / 2) * (2 * y ^ 2) / (y / 4) = 4 * π * y := by
    field_simp [ne_of_gt hy0]
  linarith

/-- Global linear growth bound on the entire closed half-strip `[-1, 1] × [0, ∞)`. -/
lemma norm_F_le_linear {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → 0 ≤ y → ‖F c (x + I * y)‖ ≤ M * (1 + y) := by
  let K : Set ℂ := Icc (-1 : ℝ) 1 ×ℂ Icc (0 : ℝ) 2
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_cont : ContinuousOn (F c) K :=
    (continuousOn_F_half_strip hc0 hc1).mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2.1⟩
  obtain ⟨M₀, hM₀⟩ := hK_compact.exists_bound_of_continuousOn hK_cont
  refine ⟨max (max M₀ 1) (4 * π), by positivity, fun x y hx1 hx2 hy => ?_⟩
  by_cases hy2 : y ≤ 2
  · have hmem : (x : ℂ) + I * (y : ℂ) ∈ K := ⟨⟨by simp [hx1], by simp [hx2]⟩, ⟨by simp [hy], by simp [hy2]⟩⟩
    have h1 := hM₀ _ hmem
    have hM1 : M₀ ≤ max (max M₀ 1) (4 * π) := le_trans (le_max_left _ _) (le_max_left _ _)
    have hMpos : 0 ≤ max (max M₀ 1) (4 * π) := by positivity
    nlinarith
  · push Not at hy2
    have h1 := norm_F_le_four_pi_mul hc0 hc1 hx1 hx2 (le_of_lt hy2)
    have hM2 : 4 * π ≤ max (max M₀ 1) (4 * π) := le_max_right _ _
    have hMpos : 0 ≤ max (max M₀ 1) (4 * π) := by positivity
    nlinarith

/-- Linear vanishing bound `‖F c (1 + i y)‖ ≤ M₁ * y` for ALL `y ≥ 0`. -/
lemma norm_F_right_ray_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ M₁ : ℝ, 0 < M₁ ∧ ∀ y : ℝ, 0 ≤ y → ‖F c (1 + I * y)‖ ≤ M₁ * y := by
  have hdiff : DifferentiableAt ℂ (F c) 1 :=
    differentiableAt_F_half_strip hc0 hc1 (by simp) (by simp) (by simp)
  have hderiv : HasDerivAt (fun y : ℝ => F c (1 + I * y)) (deriv (F c) 1 * I) 0 := by
    have h0 : (1 : ℂ) + I * ((0 : ℝ) : ℂ) = 1 := by simp
    have hlinC : HasDerivAt (fun w : ℂ => (1 : ℂ) + I * w) I (0 : ℂ) := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul I).const_add (1 : ℂ)
    have hFC : HasDerivAt (fun w : ℂ => F c (1 + I * w)) (deriv (F c) 1 * I) (0 : ℂ) := by
      have h1 : HasDerivAt (F c) (deriv (F c) 1) ((1 : ℂ) + I * (0 : ℂ)) := by
        simpa [h0] using hdiff.hasDerivAt
      exact h1.comp (0 : ℂ) hlinC
    exact hFC.comp_ofReal
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hF0 : F c ((1 : ℂ) + I * ((0 : ℝ) : ℂ)) = 0 := by simp [F_one]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend 1 zero_lt_one
  set δ' : ℝ := min (δ / 2) 2
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by norm_num)
  have hcont_mid : ContinuousOn (fun y : ℝ => ‖F c (1 + I * y)‖ / y) (Icc δ' 2) := by
    have h1 : ContinuousOn (fun y : ℝ => F c (1 + I * y)) (Icc δ' 2) := by
      refine (continuousOn_F_half_strip hc0 hc1).comp
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn ?_
      intro y hy; exact ⟨by simp, by simp, by simp; linarith [hy.1]⟩
    exact (continuous_norm.comp_continuousOn h1).div continuousOn_id
      fun y hy => ne_of_gt (lt_of_lt_of_le hδ'_pos hy.1)
  obtain ⟨M_mid, hM_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_mid
  refine ⟨max (max (‖deriv (F c) 1‖ + 1) (max M_mid 1)) (4 * π), by positivity, fun y hy => ?_⟩
  set M₁ : ℝ := max (max (‖deriv (F c) 1‖ + 1) (max M_mid 1)) (4 * π)
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [F_one]
  · by_cases hy1 : y < δ'
    · have hdist_y : dist y (0 : ℝ) < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]
        have : δ' ≤ δ / 2 := min_le_left _ _
        linarith
      have hdist := hδ (Set.mem_compl_singleton_iff.mpr (ne_of_gt hy_pos)) hdist_y
      rw [dist_eq_norm, zero_add, hF0, sub_zero] at hdist
      have hnorm_smul : ‖(y⁻¹ : ℝ) • F c (1 + I * y)‖ ≤ ‖deriv (F c) 1 * I‖ + 1 := by
        calc ‖(y⁻¹ : ℝ) • F c (1 + I * y)‖
            = ‖((y⁻¹ : ℝ) • F c (1 + I * y) - deriv (F c) 1 * I) + deriv (F c) 1 * I‖ := by ring_nf
          _ ≤ ‖(y⁻¹ : ℝ) • F c (1 + I * y) - deriv (F c) 1 * I‖ + ‖deriv (F c) 1 * I‖ := norm_add_le _ _
          _ ≤ 1 + ‖deriv (F c) 1 * I‖ := by linarith
          _ = ‖deriv (F c) 1 * I‖ + 1 := by ring
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), norm_mul,
        Complex.norm_I, mul_one] at hnorm_smul
      have hle : ‖F c (1 + I * y)‖ ≤ (‖deriv (F c) 1‖ + 1) * y := by
        calc ‖F c (1 + I * y)‖ = y * (y⁻¹ * ‖F c (1 + I * y)‖) := by field_simp [ne_of_gt hy_pos]
          _ ≤ y * (‖deriv (F c) 1‖ + 1) := mul_le_mul_of_nonneg_left hnorm_smul (le_of_lt hy_pos)
          _ = (‖deriv (F c) 1‖ + 1) * y := mul_comm _ _
      have hM1 : ‖deriv (F c) 1‖ + 1 ≤ M₁ := le_trans (le_max_left _ _) (le_max_left _ _)
      nlinarith
    · push Not at hy1
      by_cases hy2 : y ≤ 2
      · have hb := hM_mid y ⟨hy1, hy2⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hy_pos))] at hb
        have hle : ‖F c (1 + I * y)‖ ≤ M_mid * y := (div_le_iff₀ hy_pos).mp hb
        have hM2 : M_mid ≤ M₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
        nlinarith
      · push Not at hy2
        have h1 := norm_F_le_four_pi_mul hc0 hc1 (by norm_num : (-1 : ℝ) ≤ 1) le_rfl (le_of_lt hy2)
        have hM3 : 4 * π ≤ M₁ := le_max_right _ _
        simp only [Complex.ofReal_one] at h1
        nlinarith

/-! ### Elementary improper integrals for decay bounds -/

lemma tendsto_mul_exp_neg_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y : ℝ => y * Real.exp (-t * y)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => u ^ 1 * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun y : ℝ => t * y) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ht tendsto_id
  have hcomp := (h1.comp h2).const_mul (1 / t)
  simp only [mul_zero] at hcomp
  refine hcomp.congr fun y => ?_
  dsimp only [Function.comp]
  rw [pow_one, neg_mul]
  field_simp [ne_of_gt ht]

lemma tendsto_exp_neg_mul_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (fun y : ℝ => Real.exp (-t * y)) atTop (𝓝 0) := by
  have h2 : Tendsto (fun y : ℝ => t * y) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ht tendsto_id
  have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
  refine hcomp.congr fun y => ?_
  dsimp only [Function.comp]
  rw [neg_mul]

/-- Exact exponential integral `∫ y in Ioi 0, y * exp(-t * y) = 1 / t^2` for `t > 0`. -/
lemma integral_mul_exp_neg_Ioi {t : ℝ} (ht : 0 < t) :
    ∫ y in Ioi (0 : ℝ), y * Real.exp (-t * y) = 1 / t ^ 2 := by
  let G : ℝ → ℝ := fun y => -((t * y + 1) / t ^ 2) * Real.exp (-t * y)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt G (y * Real.exp (-t * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℝ => -((t * s + 1) / t ^ 2)) (-(1 / t)) y := by
      have ha : HasDerivAt (fun s : ℝ => t * s + 1) t y := by
        simpa using ((hasDerivAt_id y).const_mul t).add_const (1 : ℝ)
      exact ((ha.div_const (t ^ 2)).neg).congr_deriv (by field_simp [ne_of_gt ht])
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-t * s)) (Real.exp (-t * y) * (-t)) y := by
      have ha : HasDerivAt (fun s : ℝ => -t * s) (-t) y := by
        simpa using (hasDerivAt_id y).const_mul (-t)
      exact (Real.hasDerivAt_exp (-t * y)).comp y ha
    exact (h1.mul h2).congr_deriv (by field_simp [ne_of_gt ht]; ring)
  have htend : Tendsto G atTop (𝓝 0) := by
    have hG_eq : G = fun y => -(1 / t) * (y * Real.exp (-t * y)) - (1 / t ^ 2) * Real.exp (-t * y) := by
      ext y; dsimp only [G]; field_simp [ne_of_gt ht]; ring
    rw [hG_eq]
    have h1 := ((tendsto_mul_exp_neg_zero ht).const_mul (-(1 / t))).sub
      ((tendsto_exp_neg_mul_zero ht).const_mul (1 / t ^ 2))
    simpa [mul_zero, sub_self] using h1
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun y hy => mul_nonneg (le_of_lt hy) (le_of_lt (Real.exp_pos _))) htend
  rw [hint]
  simp [G]

lemma integrableOn_mul_exp_neg_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => y * Real.exp (-t * y)) (Ioi 0) volume := by
  let G : ℝ → ℝ := fun y => -((t * y + 1) / t ^ 2) * Real.exp (-t * y)
  have hderiv : ∀ y ∈ Ici (0 : ℝ), HasDerivAt G (y * Real.exp (-t * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℝ => -((t * s + 1) / t ^ 2)) (-(1 / t)) y := by
      have ha : HasDerivAt (fun s : ℝ => t * s + 1) t y := by
        simpa using ((hasDerivAt_id y).const_mul t).add_const (1 : ℝ)
      exact ((ha.div_const (t ^ 2)).neg).congr_deriv (by field_simp [ne_of_gt ht])
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-t * s)) (Real.exp (-t * y) * (-t)) y := by
      have ha : HasDerivAt (fun s : ℝ => -t * s) (-t) y := by
        simpa using (hasDerivAt_id y).const_mul (-t)
      exact (Real.hasDerivAt_exp (-t * y)).comp y ha
    exact (h1.mul h2).congr_deriv (by field_simp [ne_of_gt ht]; ring)
  have htend : Tendsto G atTop (𝓝 0) := by
    have hG_eq : G = fun y => -(1 / t) * (y * Real.exp (-t * y)) - (1 / t ^ 2) * Real.exp (-t * y) := by
      ext y; dsimp only [G]; field_simp [ne_of_gt ht]; ring
    rw [hG_eq]
    have h1 := ((tendsto_mul_exp_neg_zero ht).const_mul (-(1 / t))).sub
      ((tendsto_exp_neg_mul_zero ht).const_mul (1 / t ^ 2))
    simpa [mul_zero, sub_self] using h1
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun y hy => mul_nonneg (le_of_lt hy) (le_of_lt (Real.exp_pos _))) htend

lemma integrableOn_inv_sq_Ioi : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi 1) volume := by
  have hderiv : ∀ t ∈ Ici (1 : ℝ), HasDerivAt (fun s : ℝ => -(1 / s)) (1 / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    have h1 : HasDerivAt (fun s : ℝ => s⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have h2 := h1.neg
    have hfun : (fun s : ℝ => -(1 / s)) = fun s : ℝ => -(s⁻¹) := by ext s; rw [one_div]
    rw [hfun]
    exact h2.congr_deriv (by rw [neg_neg, one_div])
  have htend : Tendsto (fun s : ℝ => -(1 / s)) atTop (𝓝 0) := by
    have hfun : (fun s : ℝ => -(1 / s)) = fun s : ℝ => -(s⁻¹) := by ext s; rw [one_div]
    rw [hfun]
    have h : Tendsto (fun x : ℝ => -(x⁻¹)) atTop (𝓝 (-(0 : ℝ))) := tendsto_inv_atTop_zero.neg
    simpa only [neg_zero] using h
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ => by positivity) htend

/-! ### Contour shift theorem and `L^1` integrability of `nu c` -/

/-- **Contour Shift Theorem**: for every `c ∈ (0, 1)` and `t > 0`,
`nu c t = (1 / π) ∫ y in Ioi 0, Im(F c (1 + i y) * exp(i t)) * exp(-t y)`. -/
theorem nu_eq_contour {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht : 0 < t) :
    nu c t = (1 / π) * ∫ y in Ioi (0 : ℝ),
      (F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y) := by
  obtain ⟨M, hM_pos, hM⟩ := norm_F_le_linear hc0 hc1
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := norm_F_right_ray_le hc0 hc1
  let f : ℂ → ℂ := fun z => F c z * Complex.exp (I * (t : ℂ) * z)
  have hcauchy : ∀ R : ℝ, 0 ≤ R →
      (∫ x : ℝ in (-1 : ℝ)..1, f (x : ℂ)) - (∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I)) +
        I * (∫ y : ℝ in (0 : ℝ)..R, f (1 + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..R, f (-1 + (y : ℂ) * I)) = 0 := by
    intro R hR
    have hdiff : DifferentiableOn ℂ f (uIcc (-1 : ℝ) 1 ×ℂ uIcc (0 : ℝ) R) := by
      intro z hz
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), uIcc_of_le hR] at hz
      have hF := differentiableAt_F_half_strip hc0 hc1 hz.1.1 hz.1.2 hz.2.1
      have hexp : DifferentiableAt ℂ (fun w => Complex.exp (I * (t : ℂ) * w)) z :=
        (Complex.differentiableAt_exp.comp z ((differentiableAt_id.const_mul (I * (t : ℂ)))))
      exact (hF.mul hexp).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (-1 : ℂ) (1 + (R : ℂ) * I)
      (by simpa [Complex.add_re, Complex.add_im] using hdiff)
    simpa [Complex.add_re, Complex.add_im, smul_eq_mul] using hrect
  have hray_comb : ∀ R : ℝ, 0 ≤ R →
      I * (∫ y : ℝ in (0 : ℝ)..R, f (-1 + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (0 : ℝ)..R, f (1 + (y : ℂ) * I)) =
      ((2 * ∫ y : ℝ in (0 : ℝ)..R,
        (F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y) : ℝ) : ℂ) := by
    intro R hR
    have hcont_r : ContinuousOn (fun y : ℝ => f (1 + (y : ℂ) * I)) (uIcc 0 R) := by
      rw [uIcc_of_le hR]
      refine ((continuousOn_F_half_strip hc0 hc1).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy => ⟨by simp, by simp, by simp [hy.1]⟩).mul ?_
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
    have hcont_l : ContinuousOn (fun y : ℝ => f (-1 + (y : ℂ) * I)) (uIcc 0 R) := by
      rw [uIcc_of_le hR]
      refine ((continuousOn_F_half_strip hc0 hc1).comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun y hy => ⟨by simp, by simp, by simp [hy.1]⟩).mul ?_
      exact (Complex.continuous_exp.comp (continuous_const.mul
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).continuousOn
    rw [← mul_sub, ← intervalIntegral.integral_sub hcont_l.intervalIntegrable hcont_r.intervalIntegrable,
      ← intervalIntegral.integral_const_mul]
    have hpt : ∀ y : ℝ,
        I * (f (-1 + (y : ℂ) * I) - f (1 + (y : ℂ) * I)) =
          ((2 * ((F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y)) : ℝ) : ℂ) := by
      intro y
      have hfl : f (-1 + (y : ℂ) * I) = starRingEnd ℂ (f (1 + (y : ℂ) * I)) := by
        simp only [f]
        have hFsym : F c (-1 + (y : ℂ) * I) = starRingEnd ℂ (F c (1 + (y : ℂ) * I)) := by
          rw [← F_conj]
          have h1 : starRingEnd ℂ (1 + (y : ℂ) * I) = -((-1 : ℂ) + (y : ℂ) * I) := by
            apply Complex.ext <;> simp
          rw [h1, F_even]
        have hexpsym : Complex.exp (I * (t : ℂ) * (-1 + (y : ℂ) * I)) =
            starRingEnd ℂ (Complex.exp (I * (t : ℂ) * (1 + (y : ℂ) * I))) := by
          rw [← Complex.exp_conj]
          congr 1
          apply Complex.ext <;> simp
        rw [map_mul, hFsym, hexpsym]
      rw [hfl]
      have hconj_sub : ∀ w : ℂ, I * (starRingEnd ℂ w - w) = ((2 * w.im : ℝ) : ℂ) := by
        intro w; apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
      rw [hconj_sub]
      congr 1
      have hexp_split : f (1 + (y : ℂ) * I) =
          (F c (1 + I * y) * Complex.exp (I * t)) * (Real.exp (-t * y) : ℂ) := by
        simp only [f]
        have h1 : (1 : ℂ) + (y : ℂ) * I = 1 + I * (y : ℂ) := by ring
        have h2 : I * (t : ℂ) * (1 + I * (y : ℂ)) = I * (t : ℂ) + ((-t * y : ℝ) : ℂ) := by
          push_cast; have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I; linear_combination t * y * hI2
        rw [h1, h2, Complex.exp_add, ← Complex.ofReal_exp]
        ring
      rw [hexp_split, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  have htop_tend : Tendsto (fun R : ℝ => ∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I))
      atTop (𝓝 0) := by
    have hbound : ∀ R : ℝ, 0 ≤ R →
        ‖∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I)‖ ≤ 2 * M * (1 + R) * Real.exp (-t * R) := by
      intro R hR
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
        (C := M * (1 + R) * Real.exp (-t * R)) (f := fun x : ℝ => f ((x : ℂ) + (R : ℂ) * I))
      have h1 : ‖∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I)‖ ≤
          M * (1 + R) * Real.exp (-t * R) * |(1 : ℝ) - (-1)| := by
        apply hle
        intro x hx
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        simp only [f, norm_mul]
        have hFx : ‖F c ((x : ℂ) + (R : ℂ) * I)‖ ≤ M * (1 + R) := by
          simpa [mul_comm I] using hM x R (le_of_lt hx.1) hx.2 hR
        have hexp : ‖Complex.exp (I * (t : ℂ) * ((x : ℂ) + (R : ℂ) * I))‖ = Real.exp (-t * R) := by
          rw [Complex.norm_exp]
          congr 1
          simp [Complex.mul_re, Complex.mul_im]
        rw [hexp]
        exact mul_le_mul_of_nonneg_right hFx (le_of_lt (Real.exp_pos _))
      have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
      rw [h2] at h1
      linarith
    have hlim0 : Tendsto (fun R : ℝ => 2 * M * (1 + R) * Real.exp (-t * R)) atTop (𝓝 0) := by
      have heq : (fun R : ℝ => 2 * M * (1 + R) * Real.exp (-t * R)) =
          fun R => 2 * M * Real.exp (-t * R) + 2 * M * (R * Real.exp (-t * R)) := by
        ext R; ring
      rw [heq]
      simpa using ((tendsto_exp_neg_mul_zero ht).const_mul (2 * M)).add
        ((tendsto_mul_exp_neg_zero ht).const_mul (2 * M))
    exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, hbound⟩) hlim0
  let g_ray : ℝ → ℝ := fun y => (F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y)
  have hg_int : IntegrableOn g_ray (Ioi 0) volume := by
    have hcont : ContinuousOn g_ray (Ici 0) := by
      have hF : ContinuousOn (fun y : ℝ => F c (1 + I * y)) (Ici 0) :=
        (continuousOn_F_half_strip hc0 hc1).comp
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
          fun y hy => ⟨by simp, by simp, by simp; exact hy⟩
      exact (Complex.continuous_im.comp_continuousOn (hF.mul continuousOn_const)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    refine (integrableOn_mul_exp_neg_Ioi ht).const_mul M₁ |>.mono'
      (hcont.aestronglyMeasurable measurableSet_Ici |>.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simp only [g_ray, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have him : |(F c (1 + I * y) * Complex.exp (I * t)).im| ≤ M₁ * y := by
      calc |(F c (1 + I * y) * Complex.exp (I * t)).im|
          ≤ ‖F c (1 + I * y) * Complex.exp (I * t)‖ := Complex.abs_im_le_norm _
        _ = ‖F c (1 + I * y)‖ * ‖Complex.exp (I * t)‖ := norm_mul _ _
        _ = ‖F c (1 + I * y)‖ := by rw [Complex.norm_exp]; simp
        _ ≤ M₁ * y := hM₁ y (le_of_lt hy)
    have hmul := mul_le_mul_of_nonneg_right him (le_of_lt (Real.exp_pos (-t * y)))
    linarith
  have hray_tend : Tendsto (fun R : ℝ => ∫ y : ℝ in (0 : ℝ)..R, g_ray y)
      atTop (𝓝 (∫ y in Ioi (0 : ℝ), g_ray y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id
  have heq_R : ∀ R : ℝ, 0 ≤ R →
      2 * π * nu c t =
        (∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I)).re +
          2 * ∫ y : ℝ in (0 : ℝ)..R, g_ray y := by
    intro R hR
    have h1 := hcauchy R hR
    have h2 := hray_comb R hR
    have hbot : (∫ x : ℝ in (-1 : ℝ)..1, f (x : ℂ)) = ((2 * π * nu c t : ℝ) : ℂ) := by
      have hnu := nu_eq_complex_integral hc0 hc1 t
      have hpi_ne : (2 * (π : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
      have h := congrArg (fun w => (2 * (π : ℂ)) * w) hnu
      simp only [one_div] at h
      rw [← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul] at h
      rw [← h]; push_cast; ring
    have h3 : ((2 * π * nu c t : ℝ) : ℂ) =
        (∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I)) +
          ((2 * ∫ y : ℝ in (0 : ℝ)..R, g_ray y : ℝ) : ℂ) := by
      linear_combination h1 + h2 - hbot
    have hre := congrArg Complex.re h3
    simpa [Complex.add_re] using hre
  have hlhs_tend : Tendsto (fun _ : ℝ => 2 * π * nu c t) atTop (𝓝 (2 * π * nu c t)) :=
    tendsto_const_nhds
  have htop_re : Tendsto (fun R : ℝ => (∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I)).re)
      atTop (𝓝 0) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp htop_tend
    rw [Complex.zero_re] at h
    exact h
  have hrhs_tend : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-1 : ℝ)..1, f ((x : ℂ) + (R : ℂ) * I)).re +
        2 * ∫ y : ℝ in (0 : ℝ)..R, g_ray y)
      atTop (𝓝 (0 + 2 * ∫ y in Ioi (0 : ℝ), g_ray y)) :=
    htop_re.add (hray_tend.const_mul 2)
  have hfinal : 2 * π * nu c t = 0 + 2 * ∫ y in Ioi (0 : ℝ), g_ray y :=
    tendsto_nhds_unique (hlhs_tend.congr' (Filter.eventually_atTop.mpr ⟨0, heq_R⟩)) hrhs_tend
  have hpi_ne : π ≠ 0 := ne_of_gt Real.pi_pos
  have h2 : nu c t = (1 / π) * ∫ y in Ioi (0 : ℝ), g_ray y := by
    field_simp [hpi_ne]; linarith
  exact h2

/-- Explicit inverse-square tail bound `|nu c t| ≤ C / t^2` for all `t > 0`. -/
lemma nu_decay_bound {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → |nu c t| ≤ C / t ^ 2 := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := norm_F_right_ray_le hc0 hc1
  refine ⟨M₁ / π, by positivity, fun t ht => ?_⟩
  rw [nu_eq_contour hc0 hc1 ht, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / π)]
  have hbound_int : |∫ y in Ioi (0 : ℝ),
      (F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y)| ≤
      M₁ * ∫ y in Ioi (0 : ℝ), y * Real.exp (-t * y) := by
    calc |∫ y in Ioi (0 : ℝ), (F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y)|
        ≤ ∫ y in Ioi (0 : ℝ), |(F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Ioi (0 : ℝ), M₁ * (y * Real.exp (-t * y)) := by
          apply setIntegral_mono_on
          · have hcont : ContinuousOn (fun y : ℝ =>
                |(F c (1 + I * y) * Complex.exp (I * t)).im * Real.exp (-t * y)|) (Ici 0) := by
              have hF : ContinuousOn (fun y : ℝ => F c (1 + I * y)) (Ici 0) :=
                (continuousOn_F_half_strip hc0 hc1).comp
                  (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
                  fun y hy => ⟨by simp, by simp, by simp; exact hy⟩
              exact ((Complex.continuous_im.comp_continuousOn (hF.mul continuousOn_const)).mul
                (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).abs
            refine (integrableOn_mul_exp_neg_Ioi ht).const_mul M₁ |>.mono'
              (hcont.aestronglyMeasurable measurableSet_Ici |>.mono_measure
                (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
            rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have him : |(F c (1 + I * y) * Complex.exp (I * t)).im| ≤ M₁ * y := by
              calc |(F c (1 + I * y) * Complex.exp (I * t)).im|
                  ≤ ‖F c (1 + I * y) * Complex.exp (I * t)‖ := Complex.abs_im_le_norm _
                _ = ‖F c (1 + I * y)‖ * ‖Complex.exp (I * t)‖ := norm_mul _ _
                _ = ‖F c (1 + I * y)‖ := by rw [Complex.norm_exp]; simp
                _ ≤ M₁ * y := hM₁ y (le_of_lt hy)
            have := mul_le_mul_of_nonneg_right him (le_of_lt (Real.exp_pos (-t * y)))
            linarith
          · exact (integrableOn_mul_exp_neg_Ioi ht).const_mul M₁
          · exact measurableSet_Ioi
          · intro y hy
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have him : |(F c (1 + I * y) * Complex.exp (I * t)).im| ≤ M₁ * y := by
              calc |(F c (1 + I * y) * Complex.exp (I * t)).im|
                  ≤ ‖F c (1 + I * y) * Complex.exp (I * t)‖ := Complex.abs_im_le_norm _
                _ = ‖F c (1 + I * y)‖ * ‖Complex.exp (I * t)‖ := norm_mul _ _
                _ = ‖F c (1 + I * y)‖ := by rw [Complex.norm_exp]; simp
                _ ≤ M₁ * y := hM₁ y (le_of_lt hy)
            have := mul_le_mul_of_nonneg_right him (le_of_lt (Real.exp_pos (-t * y)))
            linarith
      _ = M₁ * ∫ y in Ioi (0 : ℝ), y * Real.exp (-t * y) := integral_const_mul _ _
  rw [integral_mul_exp_neg_Ioi ht] at hbound_int
  have h1 := mul_le_mul_of_nonneg_left hbound_int (by positivity : (0 : ℝ) ≤ 1 / π)
  have hsimp : (1 / π) * (M₁ * (1 / t ^ 2)) = (M₁ / π) / t ^ 2 := by ring
  linarith

/-- Global `L^1` integrability of `nu c`. -/
theorem integrable_nu {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : Integrable (nu c) volume := by
  obtain ⟨C, hC_pos, hdecay⟩ := nu_decay_bound hc0 hc1
  have hint_pos : IntegrableOn (nu c) (Ioi 1) volume := by
    refine (integrableOn_inv_sq_Ioi.const_mul C).mono'
      (continuous_nu hc0 hc1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    rw [Real.norm_eq_abs]
    simpa [div_eq_mul_inv] using hdecay t ht0
  have hint_mid : IntegrableOn (nu c) (Icc (-1) 1) volume :=
    (continuous_nu hc0 hc1).continuousOn.integrableOn_Icc
  have hint_neg : IntegrableOn (nu c) (Iio (-1)) volume := by
    have hmap : IntegrableOn (fun t => nu c (-t)) (Iio (-1)) volume := by
      have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 1) (f := nu c)
      have hpre : (Neg.neg ⁻¹' Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
        ext t; simp [lt_neg]
      rw [hpre] at hcomp
      exact hcomp.mpr hint_pos
    exact hmap.congr_fun (fun t _ => nu_even c t) measurableSet_Iio
  have hunion : (Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) = univ := by
    ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · left; left; exact h1
    · rcases le_or_gt t 1 with h2 | h2
      · left; right; exact ⟨h1, h2⟩
      · right; exact h2
  rw [← integrableOn_univ, ← hunion]
  exact (hint_neg.union hint_mid).union hint_pos

/-! ### Exact boundary moments `I_k c 0 0` and `I_k c k 0` via compact-rectangle Fubini -/

lemma I_k_pi (c : ℝ) (k : ℕ) : I_k c k π = 0 := by
  unfold I_k
  have h : (k : ℝ) * π + π = ((k + 1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [h, intervalIntegral.integral_same, mul_zero]

/-- Elementary cosine-exponential integral on `[-1, 1]` used in `I_k_zero`. -/
lemma integral_cos_mul_exp_re (k : ℕ) :
    (∫ x in (-1 : ℝ)..1,
        Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
          Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))).re =
    if k = 0 then 1 else 0 := by
  have hre_int :
      (∫ x in (-1 : ℝ)..1,
        Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
          Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))).re =
      ∫ x in (-1 : ℝ)..1,
        Real.cos (π * x / 2) * Real.cos (((k : ℝ) * π + π / 2) * x) := by
    have hint : IntervalIntegrable (fun x : ℝ =>
        Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
          Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))) volume (-1) 1 := by
      apply Continuous.intervalIntegrable
      exact (Complex.continuous_cos.comp
        ((continuous_const.mul Complex.continuous_ofReal).div_const 2)).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint
    change Complex.reCLM (∫ x in (-1 : ℝ)..1, _) = _
    rw [← hcomm]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    change (Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
      Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))).re = _
    have h1 : Complex.cos ((π : ℂ) * (x : ℂ) / 2) = (Real.cos (π * x / 2) : ℂ) := by
      rw [Complex.ofReal_cos]; congr 1; push_cast; ring
    have h2 : Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ)) =
        (Real.cos (((k : ℝ) * π + π / 2) * x) : ℂ) +
          I * (Real.sin (((k : ℝ) * π + π / 2) * x) : ℂ) := by
      have harg : I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ) =
          ((((k : ℝ) * π + π / 2) * x : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [h1, h2, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre_int]
  have hprod : ∀ x : ℝ,
      Real.cos (π * x / 2) * Real.cos (((k : ℝ) * π + π / 2) * x) =
      (Real.cos (((k + 1 : ℕ) : ℝ) * π * x) + Real.cos ((k : ℝ) * π * x)) / 2 := by
    intro x
    have h := Real.two_mul_cos_mul_cos (π * x / 2) (((k : ℝ) * π + π / 2) * x)
    have ha1 : π * x / 2 + ((k : ℝ) * π + π / 2) * x = ((k + 1 : ℕ) : ℝ) * π * x := by
      push_cast; ring
    have ha2 : π * x / 2 - ((k : ℝ) * π + π / 2) * x = -((k : ℝ) * π * x) := by ring
    rw [ha1, ha2, Real.cos_neg] at h
    linarith
  simp_rw [hprod]
  have hcos_int : ∀ m : ℕ, ∫ x in (-1 : ℝ)..1, Real.cos ((m : ℝ) * π * x) = if m = 0 then 2 else 0 := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp; norm_num
    · simp only [hm, ↓reduceIte]
      have hm_pos : ((m : ℝ) * π) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hm) (ne_of_gt Real.pi_pos)
      have hd : ∀ x : ℝ, HasDerivAt (fun t => Real.sin ((m : ℝ) * π * t) / ((m : ℝ) * π))
          (Real.cos ((m : ℝ) * π * x)) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => (m : ℝ) * π * t) ((m : ℝ) * π) x := by
          simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * π)
        exact ((Real.hasDerivAt_sin _).comp x h1).div_const _ |>.congr_deriv
          (by field_simp [hm_pos])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hs1 : Real.sin ((m : ℝ) * π * 1) = 0 := by
        rw [mul_one]; exact Real.sin_nat_mul_pi m
      have hs2 : Real.sin ((m : ℝ) * π * (-1)) = 0 := by
        rw [mul_neg_one, Real.sin_neg, Real.sin_nat_mul_pi m, neg_zero]
      rw [hs1, hs2]; ring
  have hc1 : IntervalIntegrable (fun x : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * π * x)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun x : ℝ => Real.cos ((k : ℝ) * π * x)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hc1 hc2, hcos_int (k + 1),
    hcos_int k]
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  split_ifs <;> ring

/-- Exact evaluation of `I_k c k 0` for all `k : ℕ`: equals `(1/2) cos(π c / 2)` for `k = 0`
and `0` for `k ≥ 1`. -/
theorem I_k_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    I_k c k 0 = if k = 0 then (1 / 2) * Real.cos (π * c / 2) else 0 := by
  unfold I_k
  rw [add_zero]
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun s : ℝ => Real.cos (π * c / 2 - c * (s - (k : ℝ) * π)) * nu c s)
    ((k : ℝ) * π + π / 2) (a := -π / 2) (b := π / 2)
  have ha : -π / 2 + ((k : ℝ) * π + π / 2) = (k : ℝ) * π := by ring
  have hb : π / 2 + ((k : ℝ) * π + π / 2) = ((k + 1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [ha, hb] at hshift
  rw [← hshift]
  let H : ℝ → ℝ → ℂ := fun u x =>
    ((Real.cos (c * u) : ℂ) * Complex.exp (I * (x : ℂ) * (u : ℂ))) *
      (F c (x : ℂ) * Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ)))
  have hH_cont : ContinuousOn (Function.uncurry H) (Icc (-π / 2) (π / 2) ×ˢ Icc (-1) 1) := by
    have hF : ContinuousOn (fun p : ℝ × ℝ => F c (p.2 : ℂ)) (Icc (-π / 2) (π / 2) ×ˢ Icc (-1) 1) :=
      (continuousOn_F_half_strip hc0 hc1).comp
        (Complex.continuous_ofReal.comp continuous_snd).continuousOn
        fun p hp => ⟨hp.2.1, hp.2.2, le_rfl⟩
    have h1 : Continuous (fun p : ℝ × ℝ =>
        (Real.cos (c * p.1) : ℂ) * Complex.exp (I * (p.2 : ℂ) * (p.1 : ℂ))) :=
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (Complex.continuous_ofReal.comp continuous_fst)))
    have h2 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (I * (p.2 : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)
    exact h1.continuousOn.mul (hF.mul h2.continuousOn)
  have hcomplex :
      ((∫ u in (-π / 2)..(π / 2),
          Real.cos (π * c / 2 - c * (u + ((k : ℝ) * π + π / 2) - (k : ℝ) * π)) *
            nu c (u + ((k : ℝ) * π + π / 2)) : ℝ) : ℂ) =
      (1 / (2 * (π : ℂ))) *
        ∫ x in (-1 : ℝ)..1,
          (F c (x : ℂ) * Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))) *
            chiHat c (-(x : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ u : ℝ,
        ((Real.cos (π * c / 2 - c * (u + ((k : ℝ) * π + π / 2) - (k : ℝ) * π)) *
            nu c (u + ((k : ℝ) * π + π / 2)) : ℝ) : ℂ) =
        (1 / (2 * (π : ℂ))) * ∫ x in (-1 : ℝ)..1, H u x := by
      intro u
      have hcos : Real.cos (π * c / 2 - c * (u + ((k : ℝ) * π + π / 2) - (k : ℝ) * π)) =
          Real.cos (c * u) := by
        have : π * c / 2 - c * (u + ((k : ℝ) * π + π / 2) - (k : ℝ) * π) = -(c * u) := by ring
        rw [this, Real.cos_neg]
      rw [Complex.ofReal_mul, hcos, nu_eq_complex_integral hc0 hc1, ← mul_assoc,
        mul_comm (Real.cos (c * u) : ℂ), mul_assoc, ← intervalIntegral.integral_const_mul]
      refine congrArg ((1 / (2 * (π : ℂ))) * ·) (intervalIntegral.integral_congr fun x _ => ?_)
      dsimp only [H]
      have hexp : Complex.exp (I * ((u + ((k : ℝ) * π + π / 2) : ℝ) : ℂ) * (x : ℂ)) =
          Complex.exp (I * (x : ℂ) * (u : ℂ)) *
            Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_swap_continuousOn (by linarith [Real.pi_pos]) (by norm_num) hH_cont]
    refine congrArg ((1 / (2 * (π : ℂ))) * ·) (intervalIntegral.integral_congr fun x _ => ?_)
    dsimp only [H]
    rw [intervalIntegral.integral_mul_const, mul_comm]
    refine congrArg ((F c (x : ℂ) * Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))) * ·) ?_
    unfold chiHat
    exact intervalIntegral.integral_congr fun u _ => by
      have harg : I * (x : ℂ) * (u : ℂ) = -I * (-(x : ℂ)) * (u : ℂ) := by ring
      rw [harg]
  have hcancel_int :
      (1 / (2 * (π : ℂ))) *
        ∫ x in (-1 : ℝ)..1,
          (F c (x : ℂ) * Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))) *
            chiHat c (-(x : ℂ)) =
      ((Real.cos (π * c / 2) / 2 : ℝ) : ℂ) *
        ∫ x in (-1 : ℝ)..1,
          Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
            Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ)) := by
    have hpt : ∀ x ∈ uIcc (-1 : ℝ) 1,
        (F c (x : ℂ) * Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))) *
            chiHat c (-(x : ℂ)) =
        ((π * Real.cos (π * c / 2) : ℝ) : ℂ) *
          (Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
            Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))) := by
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [chiHat_even]
      unfold F
      have hne : chiHat c (x : ℂ) ≠ 0 :=
        chiHat_ne_zero_half_strip hc0 hc1 (by simp [hx.1]) (by simp [hx.2]) (by simp)
      rw [Complex.ofReal_mul]
      field_simp [hne]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul, ← mul_assoc]
    congr 1
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hpi_ne]
  rw [hcancel_int] at hcomplex
  have hre_final := congrArg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre_final
  have hmul_re : (((Real.cos (π * c / 2) / 2 : ℝ) : ℂ) *
      ∫ x in (-1 : ℝ)..1, Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
        Complex.exp (I * (x : ℂ) * (((k : ℝ) * π + π / 2 : ℝ) : ℂ))).re =
      (Real.cos (π * c / 2) / 2) * (if k = 0 then 1 else 0) := by
    rw [← integral_cos_mul_exp_re k, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hmul_re] at hre_final
  rw [hre_final]
  split_ifs with hk
  · subst hk; simp; ring
  · simp

/-! ### Fubini representation and nonnegativity `0 ≤ I_k c k u` -/

/-- For `k * π + u > 0` and `u ∈ [0, π]`, `I_k c k u = (1/π) ∫ y in Ioi 0, exp(-kπy) * h_y c y u`. -/
theorem I_k_eq_contour {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {k : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ π) (hpos : 0 < (k : ℝ) * π + u) :
    I_k c k u = (1 / π) * ∫ y in Ioi (0 : ℝ), Real.exp (-((k : ℝ) * π) * y) * h_y c y u := by
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := norm_F_right_ray_le hc0 hc1
  unfold I_k
  have hshift := intervalIntegral.integral_comp_add_left
    (f := fun s : ℝ => Real.cos (π * c / 2 - c * (s - (k : ℝ) * π)) * nu c s)
    ((k : ℝ) * π) (a := u) (b := π)
  have hb : (k : ℝ) * π + π = ((k + 1 : ℕ) : ℝ) * π := by push_cast; ring
  rw [hb] at hshift
  rw [← hshift]
  set t₀ : ℝ := (k : ℝ) * π + u
  let K : ℝ → ℝ → ℝ := fun τ y =>
    (-1 : ℝ) ^ k * Real.cos (π * c / 2 - c * τ) *
      ((F c (1 + I * y) * Complex.exp (I * ((k : ℝ) * π + τ : ℝ))).im *
        Real.exp (-((k : ℝ) * π + τ) * y))
  have hK_int : IntegrableOn (Function.uncurry K) (Ioc u π ×ˢ Ioi 0) (volume.prod volume) := by
    have hdom : IntegrableOn (fun p : ℝ × ℝ => M₁ * (p.2 * Real.exp (-t₀ * p.2)))
        (Ioc u π ×ˢ Ioi 0) (volume.prod volume) := by
      have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc u π) volume := integrableOn_const
      have h2 : IntegrableOn (fun y : ℝ => M₁ * (y * Real.exp (-t₀ * y))) (Ioi 0) volume :=
        (integrableOn_mul_exp_neg_Ioi hpos).const_mul M₁
      have hprod := h1.mul_prod h2
      rw [IntegrableOn, ← Measure.prod_restrict]
      simpa using hprod
    have hcont : ContinuousOn (Function.uncurry K) (Icc u π ×ˢ Ici 0) := by
      have hF : ContinuousOn (fun p : ℝ × ℝ => F c (1 + I * p.2)) (Icc u π ×ˢ Ici 0) :=
        (continuousOn_F_half_strip hc0 hc1).comp
          (continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousOn
          fun p hp => ⟨by simp, by simp, by simp; exact hp.2⟩
      have hexp1 : Continuous (fun p : ℝ × ℝ => Complex.exp (I * (((k : ℝ) * π + p.1 : ℝ) : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)))
      have hcos : Continuous (fun p : ℝ × ℝ => (-1 : ℝ) ^ k * Real.cos (π * c / 2 - c * p.1)) :=
        continuous_const.mul (Real.continuous_cos.comp (continuous_const.sub (continuous_const.mul continuous_fst)))
      have hexp2 : Continuous (fun p : ℝ × ℝ => Real.exp (-((k : ℝ) * π + p.1) * p.2)) :=
        Real.continuous_exp.comp ((continuous_const.add continuous_fst).neg.mul continuous_snd)
      exact (hcos.continuousOn).mul
        ((Complex.continuous_im.comp_continuousOn (hF.mul hexp1.continuousOn)).mul hexp2.continuousOn)
    refine hdom.mono' ((hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Ici)).mono_measure
      (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Ioi_subset_Ici_self) le_rfl)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
    have hp1 : u < p.1 := hp.1.1
    have hp2 : 0 < p.2 := hp.2
    simp only [Function.uncurry, K, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (Real.exp_pos _)]
    have hcos_le : |Real.cos (π * c / 2 - c * p.1)| ≤ 1 := Real.abs_cos_le_one _
    have him_le : |(F c (1 + I * p.2) * Complex.exp (I * ((k : ℝ) * π + p.1 : ℝ))).im| ≤ M₁ * p.2 := by
      calc |(F c (1 + I * p.2) * Complex.exp (I * ((k : ℝ) * π + p.1 : ℝ))).im|
          ≤ ‖F c (1 + I * p.2) * Complex.exp (I * ((k : ℝ) * π + p.1 : ℝ))‖ := Complex.abs_im_le_norm _
        _ = ‖F c (1 + I * p.2)‖ * ‖Complex.exp (I * ((k : ℝ) * π + p.1 : ℝ))‖ := norm_mul _ _
        _ = ‖F c (1 + I * p.2)‖ := by rw [Complex.norm_exp]; simp
        _ ≤ M₁ * p.2 := hM₁ p.2 (le_of_lt hp2)
    have hexp_le : Real.exp (-((k : ℝ) * π + p.1) * p.2) ≤ Real.exp (-t₀ * p.2) := by
      apply Real.exp_le_exp.mpr
      dsimp only [t₀]; nlinarith
    calc |Real.cos (π * c / 2 - c * p.1)| *
          (|(F c (1 + I * p.2) * Complex.exp (I * ((k : ℝ) * π + p.1 : ℝ))).im| *
            Real.exp (-((k : ℝ) * π + p.1) * p.2))
        ≤ 1 * ((M₁ * p.2) * Real.exp (-t₀ * p.2)) := by
          apply mul_le_mul hcos_le
            (mul_le_mul him_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity))
            (by positivity) zero_le_one
      _ = M₁ * (p.2 * Real.exp (-t₀ * p.2)) := by ring
  have hlhs :
      (-1 : ℝ) ^ k * ∫ τ in u..π, Real.cos (π * c / 2 - c * ((k : ℝ) * π + τ - (k : ℝ) * π)) *
          nu c ((k : ℝ) * π + τ) =
      (1 / π) * ∫ τ in Ioc u π, ∫ y in Ioi (0 : ℝ), K τ y := by
    rw [intervalIntegral.integral_of_le hu1, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro τ hτ
    dsimp only
    have hτ_pos : 0 < (k : ℝ) * π + τ := by linarith [hτ.1]
    have hsub : (k : ℝ) * π + τ - (k : ℝ) * π = τ := by ring
    rw [hsub, nu_eq_contour hc0 hc1 hτ_pos]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp only [K]; ring
  rw [hlhs]
  congr 1
  have hK_int' : Integrable (Function.uncurry K) ((volume.restrict (Ioc u π)).prod (volume.restrict (Ioi 0))) := by
    rwa [Measure.prod_restrict]
  rw [MeasureTheory.integral_integral_swap hK_int']
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only
  rw [← intervalIntegral.integral_of_le hu1]
  have heq_inner : ∀ τ : ℝ, K τ y =
      Real.exp (-((k : ℝ) * π) * y) *
        (F c (1 + I * y) * ((Real.cos (π * c / 2 - c * τ) : ℂ) *
          Complex.exp ((I - (y : ℂ)) * (τ : ℂ)))).im := by
    intro τ
    simp only [K]
    have hexpk : Complex.exp (I * (((k : ℝ) * π + τ : ℝ) : ℂ)) =
        (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ)) := by
      have h1 : I * (((k : ℝ) * π + τ : ℝ) : ℂ) = ((k : ℕ) : ℂ) * (π * I) + I * (τ : ℂ) := by
        push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
      push_cast; rfl
    have hexp_real : Real.exp (-((k : ℝ) * π + τ) * y) =
        Real.exp (-((k : ℝ) * π) * y) * Real.exp (-y * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_c : Complex.exp ((I - (y : ℂ)) * (τ : ℂ)) =
        Complex.exp (I * (τ : ℂ)) * (Real.exp (-y * τ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexpk, hexp_real, hexp_c]
    have hmul_im : ∀ (r : ℝ) (w : ℂ), (w * (r : ℂ)).im = w.im * r := fun r w => by
      simp [Complex.mul_im]
    have h1 : (F c (1 + I * y) * (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ))).im =
        (-1 : ℝ) ^ k * (F c (1 + I * y) * Complex.exp (I * (τ : ℂ))).im := by
      rw [show F c (1 + I * y) * (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp (I * (τ : ℂ)) =
          (F c (1 + I * y) * Complex.exp (I * (τ : ℂ))) * (((-1 : ℝ) ^ k : ℝ) : ℂ) by ring,
        hmul_im, mul_comm]
    have h2 : (F c (1 + I * y) * ((Real.cos (π * c / 2 - c * τ) : ℂ) *
        (Complex.exp (I * (τ : ℂ)) * (Real.exp (-y * τ) : ℂ)))).im =
        (F c (1 + I * y) * Complex.exp (I * (τ : ℂ))).im *
          (Real.cos (π * c / 2 - c * τ) * Real.exp (-y * τ)) := by
      rw [show F c (1 + I * y) * ((Real.cos (π * c / 2 - c * τ) : ℂ) *
          (Complex.exp (I * (τ : ℂ)) * (Real.exp (-y * τ) : ℂ))) =
          (F c (1 + I * y) * Complex.exp (I * (τ : ℂ))) *
            ((Real.cos (π * c / 2 - c * τ) * Real.exp (-y * τ) : ℝ) : ℂ) by push_cast; ring,
        hmul_im]
    rw [← mul_assoc (F c (1 + I * y)), h1, h2]
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (Real.cos (π * c / 2 - c * τ) *
      (F c (1 + I * y) * Complex.exp (I * (τ : ℂ))).im *
      Real.exp (-((k : ℝ) * π) * y) * Real.exp (-y * τ)) * hpow
  simp_rw [heq_inner]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  unfold h_y J_y
  have hint_J : IntervalIntegrable (fun τ : ℝ =>
      F c (1 + I * y) * ((Real.cos (π * c / 2 - c * τ) : ℂ) *
        Complex.exp ((I - (y : ℂ)) * (τ : ℂ)))) volume u π := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      ((Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.sub (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint_J
  rw [← intervalIntegral.integral_const_mul]
  exact hcomm

/-- **Strict pointwise positivity `I_k c k u > 0`** for all `k : ℕ` and `u ∈ (0, π)`
(Lemma 2.5 in full strict form). -/
theorem I_k_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < π) :
    0 < I_k c k u := by
  have hpos : 0 < (k : ℝ) * π + u := by positivity
  rw [I_k_eq_contour hc0 hc1 (le_of_lt hu0) (le_of_lt hu1) hpos]
  refine mul_pos (by positivity) ?_
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := norm_F_right_ray_le hc0 hc1
  have hcont_J : ContinuousOn (fun y : ℝ => J_y c y u) (Ici 0) := by
    unfold J_y
    have hcont2 : Continuous (fun p : ℝ × ℝ =>
        (Real.cos (π * c / 2 - c * p.2) : ℂ) * Complex.exp ((I - (p.1 : ℂ)) * (p.2 : ℂ))) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.sub (continuous_const.mul continuous_snd)))).mul
        (Complex.continuous_exp.comp
          ((continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp continuous_snd)))
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 u π).continuousOn
  have hcont_h : ContinuousOn (fun y : ℝ => Real.exp (-((k : ℝ) * π) * y) * h_y c y u) (Ici 0) := by
    have hF : ContinuousOn (fun y : ℝ => F c (1 + I * y)) (Ici 0) :=
      (continuousOn_F_half_strip hc0 hc1).comp
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
        fun y hy => ⟨by simp, by simp, by simp; exact hy⟩
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (Complex.continuous_im.comp_continuousOn (hF.mul hcont_J))
  have hint : IntegrableOn (fun y : ℝ => Real.exp (-((k : ℝ) * π) * y) * h_y c y u) (Ioi 0) volume := by
    refine ((integrableOn_mul_exp_neg_Ioi hu0).const_mul ((π - u) * M₁)).mono'
      (hcont_h.aestronglyMeasurable measurableSet_Ici |>.mono_measure
        (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hexp_le : Real.exp (-((k : ℝ) * π) * y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_lt hy0))
    have hJ_bound : ‖J_y c y u‖ ≤ Real.exp (-u * y) * (π - u) := by
      unfold J_y
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp (-u * y))
        (a := u) (b := π) (f := fun τ : ℝ =>
          (Real.cos (π * c / 2 - c * τ) : ℂ) * Complex.exp ((I - (y : ℂ)) * (τ : ℂ))) fun τ hτ => by
        rw [uIoc_of_le (le_of_lt hu1)] at hτ
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : ((I - (y : ℂ)) * (τ : ℂ)).re = -y * τ := by simp
        rw [hre]
        calc |Real.cos (π * c / 2 - c * τ)| * Real.exp (-y * τ)
            ≤ 1 * Real.exp (-u * y) := by
              apply mul_le_mul (Real.abs_cos_le_one _)
                (Real.exp_le_exp.mpr (by nlinarith [hτ.1]))
                (le_of_lt (Real.exp_pos _)) zero_le_one
          _ = Real.exp (-u * y) := one_mul _
      rwa [abs_of_pos (sub_pos.mpr hu1)] at hb
    have hhy_bound : |h_y c y u| ≤ M₁ * y * (Real.exp (-u * y) * (π - u)) := by
      unfold h_y
      calc |(F c (1 + I * y) * J_y c y u).im|
          ≤ ‖F c (1 + I * y) * J_y c y u‖ := Complex.abs_im_le_norm _
        _ = ‖F c (1 + I * y)‖ * ‖J_y c y u‖ := norm_mul _ _
        _ ≤ (M₁ * y) * (Real.exp (-u * y) * (π - u)) :=
            mul_le_mul (hM₁ y (le_of_lt hy0)) hJ_bound (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-((k : ℝ) * π) * y) * |h_y c y u|
        ≤ 1 * (M₁ * y * (Real.exp (-u * y) * (π - u))) :=
          mul_le_mul hexp_le hhy_bound (abs_nonneg _) zero_le_one
      _ = (π - u) * M₁ * (y * Real.exp (-u * y)) := by ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun y : ℝ => Real.exp (-((k : ℝ) * π) * y) * h_y c y u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (h_y_pos hc0 hc1 hy hu0 hu1))
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsup : Ioi (0 : ℝ) ⊆ Function.support (fun y : ℝ => Real.exp (-((k : ℝ) * π) * y) * h_y c y u) ∩ Ioi 0 := by
    intro y hy
    exact ⟨ne_of_gt (mul_pos (Real.exp_pos _) (h_y_pos hc0 hc1 hy hu0 hu1)), hy⟩
  exact lt_of_lt_of_le (by simp) (measure_mono hsup)

/-- **Nonnegativity of all kernel moments `I_k c k u ≥ 0`** for all `k : ℕ` and `u ∈ [0, π]`. -/
theorem I_k_nonneg {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ π) :
    0 ≤ I_k c k u := by
  rcases eq_or_lt_of_le hu1 with rfl | hu1_lt
  · rw [I_k_pi]
  · rcases eq_or_lt_of_le hu0 with rfl | hu0_lt
    · rw [I_k_zero hc0 hc1 k]
      split_ifs
      · linarith [cos_pi_mul_div_two_pos hc0 hc1]
      · exact le_rfl
    · exact le_of_lt (I_k_pos hc0 hc1 k hu0_lt hu1_lt)

end NonlinearBohrFavard

end
