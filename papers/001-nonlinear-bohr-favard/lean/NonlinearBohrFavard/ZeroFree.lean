module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Zero-Free Half-Strip and Analytic Properties of the Dual Kernel Transform `F`

This module defines the Fourier transform `chiHat c` of the cosine window
`χ_c(u) = cos(c u) 1_{[-π/2, π/2]}(u)` and the meromorphic kernel transform
`F c z = π cos(π c / 2) cos(π z / 2) / chiHat c z`, and proves:

1. Exact closed-form evaluation of `chiHat c z` and its symmetries.
2. `chiHat c` is entire and vanishes nowhere on the closed half-strip
   `[-1, 1] × [0, ∞)` for every `c ∈ (0, 1)`.
3. Consequently, `F c` is holomorphic on an open neighborhood of the closed
   half-strip, vanishes at `±1`, and satisfies `-Im F(1 + i y) > 0` for all `y > 0`.
-/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real

namespace NonlinearBohrFavard

/-- The boundary matching parameter `α(c) = c tan(π c / 2)`. -/
def alpha (c : ℝ) : ℝ := c * Real.tan (π * c / 2)

/-- Fourier transform of the cosine window `χ_c(u) = cos(c u) 1_{[-π/2, π/2]}(u)`. -/
def chiHat (c : ℝ) (z : ℂ) : ℂ :=
  ∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.exp (-I * z * u)

/-- Closed-form transform `F_c(z) = π cos(π c / 2) cos(π z / 2) / chiHat c z`. -/
def F (c : ℝ) (z : ℂ) : ℂ :=
  (π * Real.cos (π * c / 2) : ℂ) * Complex.cos (π * z / 2) / chiHat c z

lemma alpha_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < alpha c := by
  unfold alpha
  have h1 : 0 < π * c / 2 := by positivity
  have h2 : π * c / 2 < π / 2 := by nlinarith [Real.pi_pos]
  exact mul_pos hc0 (Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2)

lemma cos_pi_mul_div_two_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < Real.cos (π * c / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

lemma sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.mpr (by linarith)
  linarith

lemma one_lt_cosh_of_pos {t : ℝ} (ht : 0 < t) : 1 < Real.cosh t := by
  rw [Real.cosh_eq]
  have he : 0 < Real.exp t := Real.exp_pos t
  have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  rw [Real.exp_neg]
  have hinv : Real.exp t * (Real.exp t)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt he)
  have hsq : 0 < (Real.exp t - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr h1)
  have hmul : 2 * Real.exp t < Real.exp t * (Real.exp t + (Real.exp t)⁻¹) := by nlinarith
  nlinarith

/-! ### Exact closed-form evaluation and symmetries of `chiHat` -/

lemma chiHat_eq_cos_integral (c : ℝ) (z : ℂ) :
    chiHat c z = ∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.cos (z * u) := by
  unfold chiHat
  have hodd : ∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.sin (z * u) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ => (Real.cos (c * u) : ℂ) * Complex.sin (z * u)) (a := -π / 2) (b := π / 2)
    have hneg : ∀ u : ℝ,
        (Real.cos (c * (-u)) : ℂ) * Complex.sin (z * ((-u : ℝ) : ℂ)) =
          -((Real.cos (c * u) : ℂ) * Complex.sin (z * (u : ℂ))) := by
      intro u
      rw [mul_neg, Real.cos_neg, Complex.ofReal_neg, mul_neg, Complex.sin_neg, mul_neg]
    have h1 : ∫ u in (-π / 2)..(π / 2),
        (Real.cos (c * (-u)) : ℂ) * Complex.sin (z * ((-u : ℝ) : ℂ)) =
        -(∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.sin (z * (u : ℂ))) := by
      simp_rw [hneg]
      exact intervalIntegral.integral_neg
    have h2 : -(π / 2 : ℝ) = -π / 2 := by ring
    have h3 : -(-π / 2 : ℝ) = π / 2 := by ring
    rw [h3, h2] at hcomp
    have hEq : ∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.sin (z * (u : ℂ)) =
        -(∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.sin (z * (u : ℂ))) :=
      hcomp.symm.trans h1
    have h2x : (2 : ℂ) * (∫ u in (-π / 2)..(π / 2),
        (Real.cos (c * u) : ℂ) * Complex.sin (z * (u : ℂ))) = 0 := by
      linear_combination hEq
    exact (mul_eq_zero.mp h2x).resolve_left two_ne_zero
  have hsplit : ∀ u : ℝ,
      (Real.cos (c * u) : ℂ) * Complex.exp (-I * z * u) =
        (Real.cos (c * u) : ℂ) * Complex.cos (z * u) -
          I * ((Real.cos (c * u) : ℂ) * Complex.sin (z * u)) := by
    intro u
    have hexp : Complex.exp (-I * z * u) = Complex.cos (z * u) - I * Complex.sin (z * u) := by
      have h := Complex.exp_mul_I (-(z * u))
      rw [Complex.cos_neg, Complex.sin_neg] at h
      convert h using 2 <;> ring
    rw [hexp]; ring
  simp_rw [hsplit]
  have hc1 : IntervalIntegrable (fun u : ℝ => (Real.cos (c * u) : ℂ) * Complex.cos (z * u))
      volume (-π / 2) (π / 2) := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal))
  have hc2 : IntervalIntegrable (fun u : ℝ => I * ((Real.cos (c * u) : ℂ) * Complex.sin (z * u)))
      volume (-π / 2) (π / 2) := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)))
  rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul, hodd, mul_zero,
    sub_zero]

lemma chiHat_even (c : ℝ) (z : ℂ) : chiHat c (-z) = chiHat c z := by
  rw [chiHat_eq_cos_integral, chiHat_eq_cos_integral]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [neg_mul, Complex.cos_neg]

lemma chiHat_conj (c : ℝ) (z : ℂ) :
    chiHat c (starRingEnd ℂ z) = starRingEnd ℂ (chiHat c z) := by
  rw [chiHat_eq_cos_integral, chiHat_eq_cos_integral]
  have hci : IntervalIntegrable (fun u : ℝ => (Real.cos (c * u) : ℂ) * Complex.cos (z * u))
      volume (-π / 2) (π / 2) := by
    apply Continuous.intervalIntegrable
    exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal))
  have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hci
  change ∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.cos ((starRingEnd ℂ z) * u) =
      Complex.conjCLE.toContinuousLinearMap (∫ u in (-π / 2)..(π / 2), (Real.cos (c * u) : ℂ) * Complex.cos (z * u))
  rw [← hcomm]
  apply intervalIntegral.integral_congr
  intro u _
  change (Real.cos (c * u) : ℂ) * Complex.cos ((starRingEnd ℂ z) * u) =
      starRingEnd ℂ ((Real.cos (c * u) : ℂ) * Complex.cos (z * u))
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

lemma F_even (c : ℝ) (z : ℂ) : F c (-z) = F c z := by
  unfold F
  rw [chiHat_even]
  have h : (π : ℂ) * (-z) / 2 = -((π : ℂ) * z / 2) := by ring
  rw [h, Complex.cos_neg]

lemma F_conj (c : ℝ) (z : ℂ) : F c (starRingEnd ℂ z) = starRingEnd ℂ (F c z) := by
  unfold F
  rw [map_div₀, map_mul, chiHat_conj, ← Complex.cos_conj]
  have h1 : starRingEnd ℂ ((π : ℂ) * (Real.cos (π * c / 2) : ℂ)) =
      (π : ℂ) * (Real.cos (π * c / 2) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  have h2 : starRingEnd ℂ ((π : ℂ) * z / 2) = (π : ℂ) * starRingEnd ℂ z / 2 := by
    rw [map_div₀, map_mul, Complex.conj_ofReal, map_ofNat]
  rw [h1, h2]

lemma F_one (c : ℝ) : F c 1 = 0 := by
  unfold F
  have h : Complex.cos ((π : ℂ) * 1 / 2) = 0 := by
    have h1 : (π : ℂ) * 1 / 2 = ((π / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  rw [h, mul_zero, zero_div]

lemma F_neg_one (c : ℝ) : F c (-1) = 0 := by
  rw [F_even, F_one]

/-- Exact closed form for `(z^2 - c^2) * chiHat c z`, valid for all `z : ℂ`. -/
lemma mul_chiHat_eq (c : ℝ) (z : ℂ) :
    (z ^ 2 - (c : ℂ) ^ 2) * chiHat c z =
      2 * z * Complex.sin ((π : ℂ) * z / 2) * (Real.cos (π * c / 2) : ℂ) -
        2 * (c : ℂ) * Complex.cos ((π : ℂ) * z / 2) * (Real.sin (π * c / 2) : ℂ) := by
  rw [chiHat_eq_cos_integral]
  let G : ℝ → ℂ := fun u =>
    z * (Real.cos (c * u) : ℂ) * Complex.sin (z * u) -
      (c : ℂ) * (Real.sin (c * u) : ℂ) * Complex.cos (z * u)
  have hderiv : ∀ u : ℝ, HasDerivAt G
      ((z ^ 2 - (c : ℂ) ^ 2) * ((Real.cos (c * u) : ℂ) * Complex.cos (z * u))) u := by
    intro u
    have h_ofReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    have hz_u : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
      simpa using h_ofReal.const_mul z
    have hcu : HasDerivAt (fun t : ℝ => c * t) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    have hcos_c : HasDerivAt (fun t : ℝ => (Real.cos (c * t) : ℂ))
        (-(Real.sin (c * u) : ℂ) * (c : ℂ)) u := by
      have h1 : HasDerivAt (fun t : ℝ => Real.cos (c * t)) (-Real.sin (c * u) * c) u :=
        (Real.hasDerivAt_cos (c * u)).comp u hcu
      simpa using h1.ofReal_comp
    have hsin_c : HasDerivAt (fun t : ℝ => (Real.sin (c * t) : ℂ))
        ((Real.cos (c * u) : ℂ) * (c : ℂ)) u := by
      have h1 : HasDerivAt (fun t : ℝ => Real.sin (c * t)) (Real.cos (c * u) * c) u :=
        (Real.hasDerivAt_sin (c * u)).comp u hcu
      simpa using h1.ofReal_comp
    have hsin_z : HasDerivAt (fun t : ℝ => Complex.sin (z * (t : ℂ)))
        (Complex.cos (z * (u : ℂ)) * z) u := by
      have h0 : HasDerivAt (fun w : ℂ => z * w) z (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).const_mul z
      exact ((Complex.hasDerivAt_sin (z * (u : ℂ))).comp (u : ℂ) h0).comp_ofReal
    have hcos_z : HasDerivAt (fun t : ℝ => Complex.cos (z * (t : ℂ)))
        (-Complex.sin (z * (u : ℂ)) * z) u := by
      have h0 : HasDerivAt (fun w : ℂ => z * w) z (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).const_mul z
      exact ((Complex.hasDerivAt_cos (z * (u : ℂ))).comp (u : ℂ) h0).comp_ofReal
    have hterm1 : HasDerivAt (fun t : ℝ => z * (Real.cos (c * t) : ℂ) * Complex.sin (z * (t : ℂ)))
        ((z * (-(Real.sin (c * u) : ℂ) * (c : ℂ))) * Complex.sin (z * (u : ℂ)) +
          (z * (Real.cos (c * u) : ℂ)) * (Complex.cos (z * (u : ℂ)) * z)) u :=
      (hcos_c.const_mul z).mul hsin_z
    have hterm2 : HasDerivAt (fun t : ℝ => (c : ℂ) * (Real.sin (c * t) : ℂ) * Complex.cos (z * (t : ℂ)))
        (((c : ℂ) * ((Real.cos (c * u) : ℂ) * (c : ℂ))) * Complex.cos (z * (u : ℂ)) +
          ((c : ℂ) * (Real.sin (c * u) : ℂ)) * (-Complex.sin (z * (u : ℂ)) * z)) u :=
      (hsin_c.const_mul (c : ℂ)).mul hcos_z
    convert hterm1.sub hterm2 using 1
    ring
  have hint : IntervalIntegrable
      (fun u : ℝ => (z ^ 2 - (c : ℂ) ^ 2) * ((Real.cos (c * u) : ℂ) * Complex.cos (z * u)))
      volume (-π / 2) (π / 2) := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul
      ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)))
  rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hint]
  dsimp only [G]
  have hc1 : c * (π / 2) = π * c / 2 := by ring
  have hc2 : c * (-π / 2) = -(π * c / 2) := by ring
  have hz1 : z * ((π / 2 : ℝ) : ℂ) = (π : ℂ) * z / 2 := by push_cast; ring
  have hz2 : z * ((-π / 2 : ℝ) : ℂ) = -((π : ℂ) * z / 2) := by push_cast; ring
  rw [hc1, hc2, hz1, hz2, Real.cos_neg, Real.sin_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

/-! ### `chiHat` is entire -/

lemma differentiable_chiHat (c : ℝ) : Differentiable ℂ (chiHat c) := by
  intro z₀
  let f : ℂ → ℝ → ℂ := fun z u => (Real.cos (c * u) : ℂ) * Complex.exp (-I * z * u)
  let f' : ℂ → ℝ → ℂ := fun z u => (Real.cos (c * u) : ℂ) * (-I * u * Complex.exp (-I * z * u))
  have hbound_val : ∃ C : ℝ, ∀ z ∈ Metric.ball z₀ 1, ∀ u ∈ uIoc (-π / 2) (π / 2),
      ‖f' z u‖ ≤ C := by
    refine ⟨(π / 2) * Real.exp ((‖z₀‖ + 1) * (π / 2)), fun z hz u hu => ?_⟩
    have hu_abs : |u| ≤ π / 2 := by
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
      rw [abs_le]
      exact ⟨by linarith [hu.1], hu.2⟩
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖z₀‖ := by linarith
        _ = ‖z₀‖ + 1 := by ring
    dsimp only [f']
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hcos : |Real.cos (c * u)| ≤ 1 := Real.abs_cos_le_one _
    have hexp : ‖Complex.exp (-I * z * (u : ℂ))‖ ≤ Real.exp ((‖z₀‖ + 1) * (π / 2)) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (-I * z * (u : ℂ)).re ≤ ‖-I * z * (u : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |u| := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
        _ ≤ (‖z₀‖ + 1) * (π / 2) := mul_le_mul hz_norm hu_abs (abs_nonneg u) (by positivity)
    calc |Real.cos (c * u)| * (|u| * ‖Complex.exp (-I * z * (u : ℂ))‖)
        ≤ 1 * ((π / 2) * Real.exp ((‖z₀‖ + 1) * (π / 2))) := by
          apply mul_le_mul hcos (mul_le_mul hu_abs hexp (norm_nonneg _) (by positivity))
            (by positivity) zero_le_one
      _ = (π / 2) * Real.exp ((‖z₀‖ + 1) * (π / 2)) := one_mul _
  rcases hbound_val with ⟨C, hC⟩
  have hf_cont : ∀ z : ℂ, Continuous (f z) := fun z =>
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hf'_cont : Continuous (f' z₀) :=
    (Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      ((continuous_const.mul Complex.continuous_ofReal).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (Metric.ball_mem_nhds z₀ zero_lt_one)
    (F := f) (F' := f') (bound := fun _ => C) (a := -π / 2) (b := π / 2) (x₀ := z₀)
  refine (hmain ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
  · exact Filter.Eventually.of_forall fun z => (hf_cont z).aestronglyMeasurable
  · exact (hf_cont z₀).intervalIntegrable _ _
  · exact hf'_cont.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u hu z hz => hC z hz u hu
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun u _ z _ => by
      dsimp only [f, f']
      have h1 : HasDerivAt (fun w : ℂ => -I * w * (u : ℂ)) (-I * (u : ℂ)) z := by
        have h := ((hasDerivAt_id z).const_mul (-I)).mul_const (u : ℂ)
        simpa [mul_assoc, mul_comm, mul_left_comm] using h
      have h2 := (Complex.hasDerivAt_exp (-I * z * (u : ℂ))).comp z h1
      have h3 := h2.const_mul (Real.cos (c * u) : ℂ)
      exact h3.congr_deriv (by ring)

/-! ### Trigonometric identity for `z * tan(π z / 2)` and zero-free half-strip -/

/-- Helper: `cos(A + B * I) ≠ 0` whenever `B > 0`. -/
lemma cos_add_mul_I_ne_zero {A B : ℝ} (hB : 0 < B) :
    Complex.cos ((A : ℂ) + (B : ℂ) * I) ≠ 0 := by
  rw [Complex.cos_add_mul_I]
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh] at him hre
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.zero_im, Complex.sub_re, Complex.mul_re,
    Complex.zero_re, mul_zero, mul_one, zero_mul, add_zero, sub_zero] at him hre
  have hcosh : 0 < Real.cosh B := Real.cosh_pos B
  have hsinh : 0 < Real.sinh B := sinh_pos_of_pos hB
  have hcosA : Real.cos A = 0 := by nlinarith
  have hsinA : Real.sin A = 0 := by nlinarith
  have h1 := Real.sin_sq_add_cos_sq A
  rw [hsinA, hcosA] at h1
  norm_num at h1

/-- Exact complex tangent identity in terms of real/hyperbolic functions. -/
lemma complex_tan_formula (x y : ℝ) (hy : 0 < y) :
    Complex.tan ((π : ℂ) * (x + I * y) / 2) =
      ((Real.sin (π * x) : ℂ) + I * (Real.sinh (π * y) : ℂ)) /
        ((Real.cos (π * x) + Real.cosh (π * y) : ℝ) : ℂ) := by
  have hden_pos : 0 < Real.cos (π * x) + Real.cosh (π * y) := by
    have h1 : -1 ≤ Real.cos (π * x) := Real.neg_one_le_cos _
    have h2 : 1 < Real.cosh (π * y) := one_lt_cosh_of_pos (by positivity)
    linarith
  have hden_ne : ((Real.cos (π * x) + Real.cosh (π * y) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hden_pos)
  set A : ℝ := π * x / 2
  set B : ℝ := π * y / 2
  have harg : (π : ℂ) * (x + I * y) / 2 = (A : ℂ) + (B : ℂ) * I := by
    simp only [A, B]; push_cast; ring
  have hcos_ne : Complex.cos ((A : ℂ) + (B : ℂ) * I) ≠ 0 :=
    cos_add_mul_I_ne_zero (by positivity)
  rw [harg, Complex.tan_eq_sin_div_cos, div_eq_div_iff hcos_ne hden_ne]
  rw [Complex.sin_add_mul_I, Complex.cos_add_mul_I]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have h2A : π * x = 2 * A := by simp only [A]; ring
  have h2B : π * y = 2 * B := by simp only [B]; ring
  rw [h2A, h2B, Real.sin_two_mul, Real.cos_two_mul, Real.sinh_two_mul, Real.cosh_two_mul]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
      Complex.sub_im]
    have hch := Real.cosh_sq_sub_sinh_sq B
    linear_combination Real.sin A * Real.cosh B * hch
  · simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_re,
      Complex.sub_re]
    have hcs := Real.sin_sq_add_cos_sq A
    have hch := Real.cosh_sq_sub_sinh_sq B
    linear_combination Real.cos A * Real.sinh B * (2 * hcs - hch)

/-- Exact imaginary part of `z tan(π z / 2)` in the upper half-plane. -/
lemma im_mul_tan_formula (x y : ℝ) (hy : 0 < y) :
    ((x + I * y) * Complex.tan ((π : ℂ) * (x + I * y) / 2)).im =
      (x * Real.sinh (π * y) + y * Real.sin (π * x)) / (Real.cos (π * x) + Real.cosh (π * y)) := by
  rw [complex_tan_formula x y hy]
  rw [mul_div_assoc', Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.mul_re]
  ring

/-- Key zero-free lemma: `z tan(π z / 2) ≠ α(c)` for `x ∈ [-1, 1]`, `y > 0`. -/
lemma z_mul_tan_ne_alpha {c x y : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hy : 0 < y) :
    (x + I * y) * Complex.tan ((π : ℂ) * (x + I * y) / 2) ≠ (alpha c : ℂ) := by
  have hden_pos : 0 < Real.cos (π * x) + Real.cosh (π * y) := by
    have h1 : -1 ≤ Real.cos (π * x) := Real.neg_one_le_cos _
    have h2 : 1 < Real.cosh (π * y) := one_lt_cosh_of_pos (by positivity)
    linarith
  have hsinh_pos : 0 < Real.sinh (π * y) := sinh_pos_of_pos (by positivity)
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · intro heq
    have him := congrArg Complex.im heq
    rw [im_mul_tan_formula x y hy, Complex.ofReal_im] at him
    have hsin_nonpos : Real.sin (π * x) ≤ 0 := by
      have h1 : Real.sin (π * (-x)) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
      rw [mul_neg, Real.sin_neg] at h1
      linarith
    have hnum_neg : x * Real.sinh (π * y) + y * Real.sin (π * x) < 0 := by nlinarith
    have hdiv_neg : (x * Real.sinh (π * y) + y * Real.sin (π * x)) /
        (Real.cos (π * x) + Real.cosh (π * y)) < 0 := div_neg_of_neg_of_pos hnum_neg hden_pos
    linarith
  · intro heq
    have hre := congrArg Complex.re heq
    rw [complex_tan_formula 0 y hy] at hre
    have h0_eq : ((0 : ℝ) : ℂ) + I * (y : ℂ) = I * (y : ℂ) := by simp
    rw [h0_eq, mul_zero, Real.sin_zero, Real.cos_zero] at hre
    rw [mul_div_assoc', Complex.div_ofReal_re] at hre
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.mul_im, zero_mul, mul_zero, one_mul, zero_add,
      sub_self, zero_sub] at hre
    have hα : 0 < alpha c := alpha_pos hc0 hc1
    have hnum_neg : -(y * Real.sinh (π * y)) < 0 := by nlinarith
    have hden_pos' : 0 < 1 + Real.cosh (π * y) := by
      have := Real.cosh_pos (π * y); linarith
    have hdiv_neg : (-(y * Real.sinh (π * y))) / (1 + Real.cosh (π * y)) < 0 :=
      div_neg_of_neg_of_pos hnum_neg hden_pos'
    linarith
  · intro heq
    have him := congrArg Complex.im heq
    rw [im_mul_tan_formula x y hy, Complex.ofReal_im] at him
    have hsin_nonneg : 0 ≤ Real.sin (π * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hnum_pos : 0 < x * Real.sinh (π * y) + y * Real.sin (π * x) := by nlinarith
    have hdiv_pos : 0 < (x * Real.sinh (π * y) + y * Real.sin (π * x)) /
        (Real.cos (π * x) + Real.cosh (π * y)) := div_pos hnum_pos hden_pos
    linarith

/-- On the real interval `[-1, 1]`, `chiHat c x` is strictly positive (as a real number). -/
lemma chiHat_real_pos {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    0 < (chiHat c (x : ℂ)).re ∧ (chiHat c (x : ℂ)).im = 0 := by
  have hreal : chiHat c (x : ℂ) =
      ((∫ u in (-π / 2)..(π / 2), Real.cos (c * u) * Real.cos (x * u) : ℝ) : ℂ) := by
    rw [chiHat_eq_cos_integral]
    have h1 : ∀ u : ℝ, (Real.cos (c * u) : ℂ) * Complex.cos ((x : ℂ) * u) =
        ((Real.cos (c * u) * Real.cos (x * u) : ℝ) : ℂ) := by
      intro u; rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_mul]
    simp_rw [h1]
    exact intervalIntegral.integral_ofReal
  rw [hreal, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  · intro u hu
    have hcu : -(π / 2) < c * u ∧ c * u < π / 2 := by
      constructor <;> nlinarith [hu.1, hu.2, Real.pi_pos]
    have hxu : -(π / 2) ≤ x * u ∧ x * u ≤ π / 2 := by
      have habs : |x * u| ≤ π / 2 := by
        rw [abs_mul]
        have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx1, hx2⟩
        have hu_abs : |u| ≤ π / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
        calc |x| * |u| ≤ 1 * (π / 2) := mul_le_mul hx_abs hu_abs (abs_nonneg u) zero_le_one
          _ = π / 2 := one_mul _
      exact abs_le.mp habs
    exact mul_nonneg (le_of_lt (Real.cos_pos_of_mem_Ioo hcu)) (Real.cos_nonneg_of_mem_Icc hxu)
  · refine ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp

/-- Main zero-free theorem: `chiHat c z ≠ 0` on the entire closed half-strip `[-1, 1] × [0, ∞)`. -/
theorem chiHat_ne_zero_half_strip {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {z : ℂ} (hx1 : -1 ≤ z.re) (hx2 : z.re ≤ 1) (hy : 0 ≤ z.im) :
    chiHat c z ≠ 0 := by
  rcases eq_or_lt_of_le hy with hy0 | hy_pos
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [← hy0])
    rw [hz]
    intro h0
    have hpos := (chiHat_real_pos hc0 hc1 hx1 hx2).1
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · have hz_eq : z = (z.re : ℂ) + I * (z.im : ℂ) := by
      apply Complex.ext <;> simp
    have hcos_ne : Complex.cos ((π : ℂ) * z / 2) ≠ 0 := by
      rw [hz_eq]
      have harg : (π : ℂ) * ((z.re : ℂ) + I * (z.im : ℂ)) / 2 =
          ((π * z.re / 2 : ℝ) : ℂ) + ((π * z.im / 2 : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg]
      exact cos_add_mul_I_ne_zero (by positivity)
    intro hchi0
    have hmul := mul_chiHat_eq c z
    rw [hchi0, mul_zero] at hmul
    have hcosc_ne : (Real.cos (π * c / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (cos_pi_mul_div_two_pos hc0 hc1))
    have htan_eq : z * Complex.tan ((π : ℂ) * z / 2) = (alpha c : ℂ) := by
      rw [Complex.tan_eq_sin_div_cos, alpha, Complex.ofReal_mul, Real.tan_eq_sin_div_cos,
        Complex.ofReal_div]
      rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hcos_ne hcosc_ne]
      linear_combination -hmul / 2
    rw [hz_eq] at htan_eq
    exact z_mul_tan_ne_alpha hc0 hc1 hx1 hx2 hy_pos htan_eq

/-- `F c` is holomorphic at every point of the closed half-strip `[-1, 1] × [0, ∞)`. -/
theorem differentiableAt_F_half_strip {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {z : ℂ} (hx1 : -1 ≤ z.re) (hx2 : z.re ≤ 1) (hy : 0 ≤ z.im) :
    DifferentiableAt ℂ (F c) z := by
  unfold F
  have hnum : DifferentiableAt ℂ
      (fun w : ℂ => ((π : ℂ) * (Real.cos (π * c / 2) : ℂ)) * Complex.cos ((π : ℂ) * w / 2)) z := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) * w / 2) z :=
      ((differentiableAt_id.const_mul (π : ℂ)).div_const 2)
    exact (Complex.differentiableAt_cos.comp z h1).const_mul _
  exact hnum.div (differentiable_chiHat c).differentiableAt
    (chiHat_ne_zero_half_strip hc0 hc1 hx1 hx2 hy)

/-! ### Exact formula on the right vertical ray `z = 1 + i y` and `-Im F(1 + i y) > 0` -/

lemma tan_pi_one_add_I_mul_div_two (y : ℝ) (hy : 0 < y) :
    Complex.tan ((π : ℂ) * (1 + I * y) / 2) =
      I * ((Real.cosh (π * y / 2) / Real.sinh (π * y / 2) : ℝ) : ℂ) := by
  have h := complex_tan_formula 1 y hy
  simp only [Complex.ofReal_one, mul_one, Real.sin_pi, Real.cos_pi, Complex.ofReal_zero,
    zero_add] at h
  rw [h]
  set B : ℝ := π * y / 2
  have h2B : π * y = 2 * B := by simp only [B]; ring
  have hsinh_pos : 0 < Real.sinh B := sinh_pos_of_pos (by positivity)
  have hden : (-1 : ℝ) + Real.cosh (2 * B) = 2 * Real.sinh B ^ 2 := by
    rw [Real.cosh_two_mul]
    have hch := Real.cosh_sq_sub_sinh_sq B
    linarith
  have hnum : Real.sinh (2 * B) = 2 * Real.sinh B * Real.cosh B := Real.sinh_two_mul B
  rw [h2B, hnum, hden]
  push_cast
  have hs : (Real.sinh B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsinh_pos)
  field_simp [hs]

/-- Exact closed form of `F c (1 + I * y)` for `y > 0`. -/
lemma F_one_add_I_mul {c y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : 0 < y) :
    let q : ℝ := Real.cosh (π * y / 2) / Real.sinh (π * y / 2)
    let N : ℂ := ((1 - c ^ 2 - y ^ 2 : ℝ) : ℂ) + I * (2 * y : ℝ)
    let D : ℂ := ((-(y * q + alpha c) : ℝ) : ℂ) + I * (q : ℝ)
    F c (1 + I * y) = ((π / 2 : ℝ) : ℂ) * N / D := by
  intro q N D
  set z : ℂ := 1 + I * y
  have hchi_ne : chiHat c z ≠ 0 :=
    chiHat_ne_zero_half_strip hc0 hc1 (by simp [z]) (by simp [z]) (by simp [z, le_of_lt hy])
  have hcos_ne : Complex.cos ((π : ℂ) * z / 2) ≠ 0 := by
    have harg : (π : ℂ) * z / 2 = ((π / 2 : ℝ) : ℂ) + ((π * y / 2 : ℝ) : ℂ) * I := by
      simp only [z]; push_cast; ring
    rw [harg]
    exact cos_add_mul_I_ne_zero (by positivity)
  have htan : Complex.tan ((π : ℂ) * z / 2) = I * (q : ℂ) := tan_pi_one_add_I_mul_div_two y hy
  have hD_eq : z * Complex.tan ((π : ℂ) * z / 2) - (alpha c : ℂ) = D := by
    rw [htan]
    apply Complex.ext
    · simp [z, D]; ring
    · simp [z, D]
  have hD_ne : D ≠ 0 := by
    rw [← hD_eq]
    exact sub_ne_zero.mpr (by
      simpa [z] using z_mul_tan_ne_alpha hc0 hc1 (by norm_num : (-1 : ℝ) ≤ 1) le_rfl hy)
  have hN_eq : z ^ 2 - (c : ℂ) ^ 2 = N := by
    apply Complex.ext <;> simp [z, N, sq] <;> ring
  have hmul := mul_chiHat_eq c z
  have hcosc : (Real.cos (π * c / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (cos_pi_mul_div_two_pos hc0 hc1))
  have hD_mul : Complex.cos ((π : ℂ) * z / 2) * (Real.cos (π * c / 2) : ℂ) * D =
      z * Complex.sin ((π : ℂ) * z / 2) * (Real.cos (π * c / 2) : ℂ) -
        (c : ℂ) * Complex.cos ((π : ℂ) * z / 2) * (Real.sin (π * c / 2) : ℂ) := by
    rw [← hD_eq, Complex.tan_eq_sin_div_cos, alpha, Real.tan_eq_sin_div_cos]
    rw [Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hcos_ne, hcosc]
  have hrel : N * chiHat c z =
      2 * (Real.cos (π * c / 2) : ℂ) * Complex.cos ((π : ℂ) * z / 2) * D := by
    rw [← hN_eq, hmul]
    linear_combination -2 * hD_mul
  unfold F
  rw [div_eq_div_iff hchi_ne hD_ne, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination -((π : ℂ) / 2) * hrel

/-- Strict negativity of `Im F(1 + i y)` (equivalently `-Im F(1 + i y) > 0`) for all `y > 0`. -/
theorem neg_im_F_one_add_I_mul_pos {c y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : 0 < y) :
    0 < -(F c (1 + I * y)).im := by
  have hF := F_one_add_I_mul hc0 hc1 hy
  dsimp only at hF
  set q : ℝ := Real.cosh (π * y / 2) / Real.sinh (π * y / 2)
  set N : ℂ := ((1 - c ^ 2 - y ^ 2 : ℝ) : ℂ) + I * (2 * y : ℝ)
  set D : ℂ := ((-(y * q + alpha c) : ℝ) : ℂ) + I * (q : ℝ)
  have hq_pos : 0 < q := div_pos (Real.cosh_pos _) (sinh_pos_of_pos (by positivity))
  have hα_pos : 0 < alpha c := alpha_pos hc0 hc1
  have hD_normsq_pos : 0 < Complex.normSq D := by
    rw [Complex.normSq_pos]
    intro h0
    have him := congrArg Complex.im h0
    simp [D] at him
    linarith
  have hrew : ((π / 2 : ℝ) : ℂ) * N / D =
      (((π / 2 : ℝ) : ℂ) * (N * starRingEnd ℂ D)) / ((Complex.normSq D : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, Complex.inv_def, Complex.ofReal_inv]
    ring
  rw [hF, hrew, Complex.div_ofReal_im]
  have hre_im : (((π / 2 : ℝ) : ℂ) * (N * starRingEnd ℂ D)).im =
      -(π / 2 * (q * (1 - c ^ 2) + q * y ^ 2 + 2 * alpha c * y)) := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, N, D]
    ring
  rw [hre_im, neg_div, neg_neg]
  have hnum_pos : 0 < π / 2 * (q * (1 - c ^ 2) + q * y ^ 2 + 2 * alpha c * y) := by
    have h1 : 0 < 1 - c ^ 2 := by nlinarith
    have h2 : 0 < q * (1 - c ^ 2) := mul_pos hq_pos h1
    have h3 : 0 < q * y ^ 2 := by positivity
    have h4 : 0 < 2 * alpha c * y := by positivity
    nlinarith [Real.pi_pos]
  exact div_pos hnum_pos hD_normsq_pos

end NonlinearBohrFavard

end
