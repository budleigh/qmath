module

public import NonlinearBohrFavard.ZeroFree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Pointwise Positivity of the Contour Integrand `h_y(u)`

This module defines the contour integral factor
`J_y(u) = ∫ τ in u..π, cos(π c / 2 - c τ) exp((i - y) τ) dτ`
and the real-valued kernel slice `h_y(u) = Im(F_c(1 + i y) J_y(u))`, and proves:

1. Exact cancellation at `u = 0`: `F_c(1 + i y) J_y(0) = (π/2) cos(π c / 2) (1 - exp(-π y)) ∈ ℝ`,
   hence `h_y(0) = 0` (and trivially `h_y(π) = 0`).
2. Exact derivative formula for `h_y'(u)`.
3. **Unimodal Pointwise Positivity** (`h_y_pos`): for all `c ∈ (0, 1)`, `y > 0`, and `u ∈ (0, π)`,
   `h_y c y u > 0`.
-/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real

namespace NonlinearBohrFavard

/-- The contour integral tail `J_y(u) = ∫ τ in u..π, cos(π c / 2 - c τ) exp((i - y) τ) dτ`. -/
def J_y (c y u : ℝ) : ℂ :=
  ∫ τ in u..π, (Real.cos (π * c / 2 - c * τ) : ℂ) * Complex.exp ((I - (y : ℂ)) * (τ : ℂ))

/-- The slice integrand `h_y(u) = Im(F_c(1 + i y) J_y(u))`. -/
def h_y (c y u : ℝ) : ℝ :=
  (F c (1 + I * y) * J_y c y u).im

lemma h_y_pi (c y : ℝ) : h_y c y π = 0 := by
  simp [h_y, J_y]

/-- Exact shift identity `J_y(0) = i e^{-π y / 2} chiHat_c(1 + i y)`. -/
lemma J_y_zero (c y : ℝ) :
    J_y c y 0 = I * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) * chiHat c (1 + I * y) := by
  rw [← chiHat_even c (1 + I * y)]
  unfold J_y chiHat
  have hcomp := intervalIntegral.integral_comp_add_right
    (f := fun τ : ℝ => (Real.cos (π * c / 2 - c * τ) : ℂ) *
      Complex.exp ((I - (y : ℂ)) * (τ : ℂ))) (π / 2) (a := -π / 2) (b := π / 2)
  have ha : -π / 2 + π / 2 = (0 : ℝ) := by ring
  have hb : π / 2 + π / 2 = π := by ring
  rw [ha, hb] at hcomp
  rw [← hcomp]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  have hcos : Real.cos (π * c / 2 - c * (s + π / 2)) = Real.cos (c * s) := by
    have h1 : π * c / 2 - c * (s + π / 2) = -(c * s) := by ring
    rw [h1, Real.cos_neg]
  rw [hcos]
  have hI : I = Complex.exp (I * ((π / 2 : ℝ) : ℂ)) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_shift : Complex.exp ((I - (y : ℂ)) * ((s + π / 2 : ℝ) : ℂ)) =
      I * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) *
        Complex.exp (-I * (-(1 + I * (y : ℂ))) * (s : ℂ)) := by
    calc Complex.exp ((I - (y : ℂ)) * ((s + π / 2 : ℝ) : ℂ))
        = Complex.exp (I * ((π / 2 : ℝ) : ℂ) + (-((π * y / 2 : ℝ) : ℂ)) +
            (-I * (-(1 + I * (y : ℂ))) * (s : ℂ))) := by
          congr 1; push_cast
          have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
          linear_combination -s * y * hI2
      _ = Complex.exp (I * ((π / 2 : ℝ) : ℂ)) * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) *
            Complex.exp (-I * (-(1 + I * (y : ℂ))) * (s : ℂ)) := by
          rw [Complex.exp_add, Complex.exp_add]
      _ = I * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) *
            Complex.exp (-I * (-(1 + I * (y : ℂ))) * (s : ℂ)) := by
          rw [← hI]
  rw [hexp_shift]
  ring

/-- Exact cancellation of `chiHat c (1 + I * y)`: the product `F_c(1 + i y) J_y(0)` is real. -/
lemma F_mul_J_y_zero {c y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : 0 < y) :
    F c (1 + I * y) * J_y c y 0 =
      ((π / 2 * Real.cos (π * c / 2) * (1 - Real.exp (-(π * y))) : ℝ) : ℂ) := by
  rw [J_y_zero]
  unfold F
  have hchi_ne : chiHat c (1 + I * y) ≠ 0 :=
    chiHat_ne_zero_half_strip hc0 hc1 (by simp) (by simp) (by simp [le_of_lt hy])
  have hcancel :
      ((π * Real.cos (π * c / 2) : ℂ) * Complex.cos ((π : ℂ) * (1 + I * y) / 2) /
          chiHat c (1 + I * y)) *
        (I * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) * chiHat c (1 + I * y)) =
      (π * Real.cos (π * c / 2) : ℂ) *
        (I * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) * Complex.cos ((π : ℂ) * (1 + I * y) / 2)) := by
    field_simp [hchi_ne]
  rw [hcancel]
  have hcos : Complex.cos ((π : ℂ) * (1 + I * y) / 2) =
      -((Real.sinh (π * y / 2) : ℂ) * I) := by
    have harg : (π : ℂ) * (1 + I * y) / 2 = ((π / 2 : ℝ) : ℂ) + ((π * y / 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [harg, Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_sinh, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hcos]
  have hsinh_exp :
      I * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) * (-((Real.sinh (π * y / 2) : ℂ) * I)) =
        (((1 - Real.exp (-(π * y))) / 2 : ℝ) : ℂ) := by
    have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
    have h1 : I * Complex.exp (-((π * y / 2 : ℝ) : ℂ)) * (-((Real.sinh (π * y / 2) : ℂ) * I)) =
        Complex.exp (-((π * y / 2 : ℝ) : ℂ)) * (Real.sinh (π * y / 2) : ℂ) := by
      linear_combination -(Complex.exp (-((π * y / 2 : ℝ) : ℂ)) * (Real.sinh (π * y / 2) : ℂ)) * hI2
    rw [h1, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    rw [Real.sinh_eq]
    have hexp1 : Real.exp (-(π * y / 2)) * Real.exp (π * y / 2) = 1 := by
      rw [← Real.exp_add]; simp
    have hexp2 : Real.exp (-(π * y / 2)) * Real.exp (-(π * y / 2)) = Real.exp (-(π * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [hsinh_exp]
  push_cast
  ring

/-- `h_y c y 0 = 0` for all `c ∈ (0, 1)` and `y > 0`. -/
theorem h_y_zero {c y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : 0 < y) :
    h_y c y 0 = 0 := by
  unfold h_y
  rw [F_mul_J_y_zero hc0 hc1 hy, Complex.ofReal_im]

/-- Exact derivative of `h_y c y` at any `u : ℝ`. -/
theorem hasDerivAt_h_y (c y u : ℝ) :
    HasDerivAt (h_y c y)
      (-Real.cos (π * c / 2 - c * u) * Real.exp (-u * y) *
        ((F c (1 + I * y)).im * Real.cos u + (F c (1 + I * y)).re * Real.sin u)) u := by
  let g : ℝ → ℂ := fun τ =>
    (Real.cos (π * c / 2 - c * τ) : ℂ) * Complex.exp ((I - (y : ℂ)) * (τ : ℂ))
  have hg_cont : Continuous g := by
    refine (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.sub (continuous_const.mul continuous_id)))).mul ?_
    exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hJ_deriv : HasDerivAt (J_y c y) (-g u) u := by
    have h1 : ∀ t : ℝ, J_y c y t = -(∫ τ in π..t, g τ) := fun t => by
      unfold J_y
      rw [intervalIntegral.integral_symm t π, neg_neg]
    have hfun : J_y c y = fun t : ℝ => -(∫ τ in π..t, g τ) := funext h1
    rw [hfun]
    have hftc : HasDerivAt (fun t : ℝ => ∫ τ in π..t, g τ) (g u) u :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable π u)
        hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter
        hg_cont.continuousAt
    exact hftc.neg
  have hprod : HasDerivAt (fun t => F c (1 + I * y) * J_y c y t) (F c (1 + I * y) * (-g u)) u :=
    hJ_deriv.const_mul (F c (1 + I * y))
  have him : HasDerivAt (h_y c y) (F c (1 + I * y) * (-g u)).im u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hprod
  refine him.congr_deriv ?_
  have hexp : Complex.exp ((I - (y : ℂ)) * (u : ℂ)) =
      (Real.exp (-u * y) : ℂ) * ((Real.cos u : ℂ) + I * (Real.sin u : ℂ)) := by
    have hsplit : (I - (y : ℂ)) * (u : ℂ) = ((-u * y : ℝ) : ℂ) + (u : ℂ) * I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  dsimp only [g]
  rw [hexp]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_im, Complex.neg_re,
    Complex.add_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- **Unimodal Pointwise Positivity Theorem**: `h_y c y u > 0` for all `c ∈ (0, 1)`, `y > 0`,
and `u ∈ (0, π)`. -/
theorem h_y_pos {c y u : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : 0 < y)
    (hu0 : 0 < u) (hu1 : u < π) :
    0 < h_y c y u := by
  set A : ℝ := -(F c (1 + I * y)).im
  set B : ℝ := -(F c (1 + I * y)).re
  have hA_pos : 0 < A := neg_im_F_one_add_I_mul_pos hc0 hc1 hy
  set θ : ℝ := Real.arctan (B / A)
  set ustar : ℝ := π / 2 + θ
  have hθ_lo : -(π / 2) < θ := Real.neg_pi_div_two_lt_arctan (B / A)
  have hθ_hi : θ < π / 2 := Real.arctan_lt_pi_div_two (B / A)
  have hustar_lo : 0 < ustar := by dsimp only [ustar]; linarith
  have hustar_hi : ustar < π := by dsimp only [ustar]; linarith
  -- Key identity: A * cos t + B * sin t = (A / cos θ) * sin(ustar - t)
  have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have htrig : ∀ t : ℝ,
      A * Real.cos t + B * Real.sin t = (A / Real.cos θ) * Real.sin (ustar - t) := by
    intro t
    have htanθ : Real.sin θ / Real.cos θ = B / A := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hsinθ : Real.sin θ = (B / A) * Real.cos θ := by
      field_simp [ne_of_gt hcosθ_pos] at htanθ ⊢
      linarith
    have hsub : Real.sin (ustar - t) = Real.cos (θ - t) := by
      have h1 : ustar - t = (θ - t) + π / 2 := by simp only [ustar]; ring
      rw [h1, Real.sin_add_pi_div_two]
    rw [hsub, Real.cos_sub, hsinθ]
    field_simp [ne_of_gt hcosθ_pos, ne_of_gt hA_pos]
  have hderiv_sign : ∀ t : ℝ,
      deriv (h_y c y) t =
        Real.cos (π * c / 2 - c * t) * Real.exp (-t * y) *
          (A / Real.cos θ) * Real.sin (ustar - t) := by
    intro t
    rw [(hasDerivAt_h_y c y t).deriv]
    have hAB : -Real.cos (π * c / 2 - c * t) * Real.exp (-t * y) *
        ((F c (1 + I * y)).im * Real.cos t + (F c (1 + I * y)).re * Real.sin t) =
        Real.cos (π * c / 2 - c * t) * Real.exp (-t * y) * (A * Real.cos t + B * Real.sin t) := by
      simp only [A, B]; ring
    rw [hAB, htrig t]
    ring
  have hcont : Continuous (h_y c y) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_h_y c y t).continuousAt
  have hcos_pos_on : ∀ t ∈ Icc (0 : ℝ) π, 0 < Real.cos (π * c / 2 - c * t) := by
    intro t ht
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  -- Split on whether u ≤ ustar or ustar ≤ u
  rcases le_total u ustar with hle | hge
  · -- On [0, ustar], h_y is strictly increasing, so h_y u > h_y 0 = 0
    have hmono : StrictMonoOn (h_y c y) (Icc 0 ustar) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 ustar) hcont.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [hderiv_sign t]
      have h1 : 0 < Real.cos (π * c / 2 - c * t) :=
        hcos_pos_on t ⟨le_of_lt ht.1, le_of_lt (lt_trans ht.2 hustar_hi)⟩
      have h2 : 0 < Real.exp (-t * y) := Real.exp_pos _
      have h3 : 0 < A / Real.cos θ := div_pos hA_pos hcosθ_pos
      have h4 : 0 < Real.sin (ustar - t) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, hustar_hi])
      positivity
    have hlt := hmono ⟨le_rfl, le_of_lt hustar_lo⟩ ⟨le_of_lt hu0, hle⟩ hu0
    rwa [h_y_zero hc0 hc1 hy] at hlt
  · -- On [ustar, π], h_y is strictly decreasing, so h_y u > h_y π = 0
    have hanti : StrictAntiOn (h_y c y) (Icc ustar π) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc ustar π) hcont.continuousOn
      intro t ht
      rw [interior_Icc] at ht
      rw [hderiv_sign t]
      have h1 : 0 < Real.cos (π * c / 2 - c * t) :=
        hcos_pos_on t ⟨le_of_lt (lt_trans hustar_lo ht.1), le_of_lt ht.2⟩
      have h2 : 0 < Real.exp (-t * y) := Real.exp_pos _
      have h3 : 0 < A / Real.cos θ := div_pos hA_pos hcosθ_pos
      have h4 : Real.sin (ustar - t) < 0 := by
        have hpos : 0 < Real.sin (t - ustar) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, hustar_lo])
        have heq : Real.sin (ustar - t) = -Real.sin (t - ustar) := by
          rw [← Real.sin_neg]; congr 1; ring
        linarith
      have hprod : 0 < Real.cos (π * c / 2 - c * t) * Real.exp (-t * y) * (A / Real.cos θ) := by
        positivity
      nlinarith
    have hlt := hanti ⟨hge, le_of_lt hu1⟩ ⟨le_of_lt hustar_hi, le_rfl⟩ hu1
    rwa [h_y_pi c y] at hlt

end NonlinearBohrFavard

end
