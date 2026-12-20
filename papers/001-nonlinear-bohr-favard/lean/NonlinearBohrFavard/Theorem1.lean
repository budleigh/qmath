module

public import NonlinearBohrFavard.ContourKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# Theorem 1: The Sharp Nonlinear (Arcsine) Bohr–Favard Inequality

This module proves **Theorem 1** from first principles with zero `sorry` and zero custom axioms:

Let `c ∈ (0, 1)`, and let `φ : ℝ → ℝ` be globally Lipschitz with `|φ t| ≤ 1` for all `t : ℝ`
and satisfying the spherical speed bound `φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1` a.e.
(equivalently, `arcsin ∘ φ` is globally `c`-Lipschitz; see `FourierEquivalence.lean`).

- If `φ` is orthogonal to the bandlimited kernel `nu c` (`∫ t, nu c t * φ t = 0`), then
  `φ 0 ≤ Real.sin (π * c / 2)` (`nonlinear_bohr_favard_zero`).
- If all translates of `φ` are orthogonal to `nu c` (`∀ t₀, ∫ t, nu c t * φ (t + t₀) = 0`,
  which follows from distributional Fourier support in `(-∞, -1] ∪ [1, ∞)` by
  `FourierEquivalence.lean`), then for every `t₀ : ℝ`,
  `|φ t₀| ≤ Real.sin (π * c / 2)` (`nonlinear_bohr_favard`).

Moreover, equality is attained at `t₀ = 0` by the explicit even, `2π`-periodic,
`π`-antiperiodic sine-triangle wave
  `phiStar c t = Real.sin (c * Real.arcsin (Real.cos t))`
(`nonlinear_bohr_favard_sharp`).
-/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real

namespace NonlinearBohrFavard

/-! ### The extremal sine-triangle wave `phiStar c t = sin(c * arcsin(cos t))` -/

/-- The sharp extremal wave `φ_c⋆(t) = sin(c arcsin(cos t))`. -/
def phiStar (c t : ℝ) : ℝ := Real.sin (c * Real.arcsin (Real.cos t))

lemma phiStar_zero (c : ℝ) : phiStar c 0 = Real.sin (π * c / 2) := by
  unfold phiStar
  rw [Real.cos_zero, Real.arcsin_one]
  congr 1; ring

lemma phiStar_even (c t : ℝ) : phiStar c (-t) = phiStar c t := by
  unfold phiStar; rw [Real.cos_neg]

lemma phiStar_add_pi (c t : ℝ) : phiStar c (t + π) = -phiStar c t := by
  unfold phiStar
  rw [Real.cos_add_pi, Real.arcsin_neg, mul_neg, Real.sin_neg]

lemma phiStar_add_nat_mul_pi (c : ℝ) (k : ℕ) (u : ℝ) :
    phiStar c ((k : ℝ) * π + u) = (-1 : ℝ) ^ k * phiStar c u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ((k + 1 : ℕ) : ℝ) * π + u = ((k : ℝ) * π + u) + π := by push_cast; ring
    rw [h, phiStar_add_pi, ih, pow_succ]
    ring

lemma phiStar_on_Icc (c : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ π) :
    phiStar c u = Real.sin (π * c / 2 - c * u) := by
  unfold phiStar
  have hcos : Real.cos u = Real.sin (π / 2 - u) := (Real.sin_pi_div_two_sub u).symm
  rw [hcos, Real.arcsin_sin (by linarith) (by linarith)]
  congr 1; ring

lemma phiStar_on_interval (c : ℝ) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) * π ≤ t) (ht1 : t ≤ ((k + 1 : ℕ) : ℝ) * π) :
    phiStar c t = (-1 : ℝ) ^ k * Real.sin (π * c / 2 - c * (t - (k : ℝ) * π)) := by
  have hu0 : 0 ≤ t - (k : ℝ) * π := by linarith
  have hu1 : t - (k : ℝ) * π ≤ π := by push_cast at ht1; linarith
  have heq : t = (k : ℝ) * π + (t - (k : ℝ) * π) := by ring
  conv_lhs => rw [heq]
  rw [phiStar_add_nat_mul_pi, phiStar_on_Icc c hu0 hu1]

lemma hasDerivAt_phiStar_Ioo (c : ℝ) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) * π < t) (ht1 : t < ((k + 1 : ℕ) : ℝ) * π) :
    HasDerivAt (phiStar c)
      (-c * (-1 : ℝ) ^ k * Real.cos (π * c / 2 - c * (t - (k : ℝ) * π))) t := by
  have heq : phiStar c =ᶠ[𝓝 t]
      fun s => (-1 : ℝ) ^ k * Real.sin (π * c / 2 - c * (s - (k : ℝ) * π)) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    exact phiStar_on_interval c k (le_of_lt hs.1) (le_of_lt hs.2)
  have h1 : HasDerivAt (fun s : ℝ => π * c / 2 - c * (s - (k : ℝ) * π)) (-c) t := by
    have ha : HasDerivAt (fun s : ℝ => s - (k : ℝ) * π) 1 t := (hasDerivAt_id t).sub_const _
    have hb := ha.const_mul c
    simpa using hb.const_sub (π * c / 2)
  have h2 := ((Real.hasDerivAt_sin _).comp t h1).const_mul ((-1 : ℝ) ^ k)
  exact (h2.congr_of_eventuallyEq heq).congr_deriv (by ring)

lemma abs_phiStar_le_one (c t : ℝ) : |phiStar c t| ≤ 1 := Real.abs_sin_le_one _

lemma phiStar_add_int_mul_pi (c : ℝ) (m : ℤ) (u : ℝ) :
    phiStar c ((m : ℝ) * π + u) = (-1 : ℝ) ^ m * phiStar c u := by
  have hcos_int : Real.cos ((m : ℝ) * π + u) = (-1 : ℝ) ^ m * Real.cos u := by
    rw [Real.cos_add, Real.cos_int_mul_pi, Real.sin_int_mul_pi]; ring
  unfold phiStar
  rw [hcos_int]
  rcases Int.even_or_odd m with hm_ev | hm_odd
  · rw [hm_ev.neg_one_zpow, one_mul, one_mul]
  · rw [hm_odd.neg_one_zpow, neg_one_mul, neg_one_mul, Real.arcsin_neg, mul_neg, Real.sin_neg]

lemma phiStar_on_int_interval (c : ℝ) (m : ℤ) {t : ℝ}
    (ht0 : (m : ℝ) * π ≤ t) (ht1 : t ≤ ((m + 1 : ℤ) : ℝ) * π) :
    phiStar c t = (-1 : ℝ) ^ m * Real.sin (π * c / 2 - c * (t - (m : ℝ) * π)) := by
  have hu0 : 0 ≤ t - (m : ℝ) * π := by linarith
  have hu1 : t - (m : ℝ) * π ≤ π := by push_cast at ht1; linarith
  have heq : t = (m : ℝ) * π + (t - (m : ℝ) * π) := by ring
  conv_lhs => rw [heq]
  rw [phiStar_add_int_mul_pi, phiStar_on_Icc c hu0 hu1]

lemma hasDerivAt_phiStar_int_Ioo (c : ℝ) (m : ℤ) {t : ℝ}
    (ht0 : (m : ℝ) * π < t) (ht1 : t < ((m + 1 : ℤ) : ℝ) * π) :
    HasDerivAt (phiStar c)
      (-c * (-1 : ℝ) ^ m * Real.cos (π * c / 2 - c * (t - (m : ℝ) * π))) t := by
  have heq : phiStar c =ᶠ[𝓝 t]
      fun s => (-1 : ℝ) ^ m * Real.sin (π * c / 2 - c * (s - (m : ℝ) * π)) := by
    filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
    exact phiStar_on_int_interval c m (le_of_lt hs.1) (le_of_lt hs.2)
  have h1 : HasDerivAt (fun s : ℝ => π * c / 2 - c * (s - (m : ℝ) * π)) (-c) t := by
    have ha : HasDerivAt (fun s : ℝ => s - (m : ℝ) * π) 1 t := (hasDerivAt_id t).sub_const _
    have hb := ha.const_mul c
    simpa using hb.const_sub (π * c / 2)
  have h2 := ((Real.hasDerivAt_sin _).comp t h1).const_mul ((-1 : ℝ) ^ m)
  exact (h2.congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- `phiStar c` is globally `c`-Lipschitz on `ℝ` for every `c ≥ 0`. -/
lemma lipschitzWith_phiStar {c : ℝ} (hc0 : 0 ≤ c) :
    LipschitzWith (Real.toNNReal c) (phiStar c) := by
  have hcell : ∀ (m : ℤ) (x y : ℝ),
      (m : ℝ) * π ≤ x → x ≤ ((m + 1 : ℤ) : ℝ) * π →
      (m : ℝ) * π ≤ y → y ≤ ((m + 1 : ℤ) : ℝ) * π →
      |phiStar c x - phiStar c y| ≤ c * |x - y| := by
    intro m x y hx0 hx1 hy0 hy1
    rw [phiStar_on_int_interval c m hx0 hx1, phiStar_on_int_interval c m hy0 hy1, ← mul_sub, abs_mul]
    have hpow1 : |(-1 : ℝ) ^ m| = 1 := by
      rcases Int.even_or_odd m with h | h <;> simp [h.neg_one_zpow]
    rw [hpow1, one_mul]
    have hsin := Real.lipschitzWith_sin.dist_le_mul
      (π * c / 2 - c * (x - (m : ℝ) * π)) (π * c / 2 - c * (y - (m : ℝ) * π))
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hsin
    have hsub : (π * c / 2 - c * (x - (m : ℝ) * π)) - (π * c / 2 - c * (y - (m : ℝ) * π)) =
        -(c * (x - y)) := by ring
    rw [hsub, abs_neg, abs_mul, abs_of_nonneg hc0] at hsin
    exact hsin
  have hle_case : ∀ (n : ℕ) (x y : ℝ), x ≤ y → ⌊y / π⌋ - ⌊x / π⌋ ≤ (n : ℤ) →
      |phiStar c x - phiStar c y| ≤ c * (y - x) := by
    intro n
    induction n with
    | zero =>
      intro x y hxy hdiff
      have hfl_le : ⌊x / π⌋ ≤ ⌊y / π⌋ :=
        Int.floor_mono (div_le_div_of_nonneg_right hxy (le_of_lt Real.pi_pos))
      have hfl_eq : ⌊x / π⌋ = ⌊y / π⌋ := by omega
      set m : ℤ := ⌊x / π⌋
      have hx0 : (m : ℝ) * π ≤ x := by
        have := Int.floor_le (x / π)
        exact (le_div_iff₀ Real.pi_pos).mp this
      have hx1 : x ≤ ((m + 1 : ℤ) : ℝ) * π := by
        have := le_of_lt (Int.lt_floor_add_one (x / π))
        have h1 : x ≤ ((m : ℝ) + 1) * π := (div_le_iff₀ Real.pi_pos).mp this
        simpa [Int.cast_add, Int.cast_one] using h1
      have hy0 : (m : ℝ) * π ≤ y := by linarith
      have hy1 : y ≤ ((m + 1 : ℤ) : ℝ) * π := by
        have := le_of_lt (Int.lt_floor_add_one (y / π))
        rw [← hfl_eq] at this
        have h1 : y ≤ ((m : ℝ) + 1) * π := (div_le_iff₀ Real.pi_pos).mp this
        simpa [Int.cast_add, Int.cast_one] using h1
      have h := hcell m x y hx0 hx1 hy0 hy1
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
      exact h
    | succ n ih =>
      intro x y hxy hdiff
      by_cases hsame : ⌊y / π⌋ - ⌊x / π⌋ ≤ (n : ℤ)
      · exact ih x y hxy hsame
      · set m : ℤ := ⌊x / π⌋
        set z : ℝ := ((m + 1 : ℤ) : ℝ) * π
        have hx0 : (m : ℝ) * π ≤ x := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (x / π))
        have hx1 : x ≤ z := by
          have := le_of_lt (Int.lt_floor_add_one (x / π))
          have h1 : x ≤ ((m : ℝ) + 1) * π := (div_le_iff₀ Real.pi_pos).mp this
          simpa [z, Int.cast_add, Int.cast_one] using h1
        have hzy : z ≤ y := by
          have hm1 : m + 1 ≤ ⌊y / π⌋ := by omega
          have h1 : ((m + 1 : ℤ) : ℝ) ≤ y / π :=
            le_trans (Int.cast_le.mpr hm1) (Int.floor_le (y / π))
          exact (le_div_iff₀ Real.pi_pos).mp h1
        have hz_fl : ⌊z / π⌋ = m + 1 := by
          have hdiv : z / π = ((m + 1 : ℤ) : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt Real.pi_pos)
          rw [hdiv, Int.floor_intCast]
        have h1 : |phiStar c x - phiStar c z| ≤ c * (z - x) := by
          have := hcell m x z hx0 hx1 (by simp only [z]; push_cast; linarith [Real.pi_pos]) le_rfl
          rw [abs_sub_comm x z, abs_of_nonneg (sub_nonneg.mpr hx1)] at this
          exact this
        have h2 : |phiStar c z - phiStar c y| ≤ c * (y - z) :=
          ih z y hzy (by rw [hz_fl]; omega)
        calc |phiStar c x - phiStar c y|
            ≤ |phiStar c x - phiStar c z| + |phiStar c z - phiStar c y| := abs_sub_le _ _ _
          _ ≤ c * (z - x) + c * (y - z) := add_le_add h1 h2
          _ = c * (y - x) := by ring
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal c hc0]
  rcases le_total x y with hxy | hyx
  · have hfl : 0 ≤ ⌊y / π⌋ - ⌊x / π⌋ :=
      sub_nonneg.mpr (Int.floor_mono (div_le_div_of_nonneg_right hxy (le_of_lt Real.pi_pos)))
    have h := hle_case (⌊y / π⌋ - ⌊x / π⌋).toNat x y hxy (by omega)
    rwa [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  · have hfl : 0 ≤ ⌊x / π⌋ - ⌊y / π⌋ :=
      sub_nonneg.mpr (Int.floor_mono (div_le_div_of_nonneg_right hyx (le_of_lt Real.pi_pos)))
    have h := hle_case (⌊x / π⌋ - ⌊y / π⌋).toNat y x hyx (by omega)
    rw [abs_sub_comm (phiStar c x), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact h

/-- `phiStar c` attains exact spherical speed equality `φ(t)^2 + (φ'(t)/c)^2 = 1` for a.e. `t ∈ ℝ`. -/
lemma phiStar_speed_ae {c : ℝ} (hc0 : 0 < c) :
    ∀ᵐ t ∂volume, phiStar c t ^ 2 + (deriv (phiStar c) t / c) ^ 2 = 1 := by
  have hnull : volume (Set.range (fun m : ℤ => (m : ℝ) * π)) = 0 :=
    (Set.countable_range _).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∉ Set.range (fun m : ℤ => (m : ℝ) * π) := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hnull
  filter_upwards [hae] with t ht
  set m : ℤ := ⌊t / π⌋
  have ht0_le : (m : ℝ) * π ≤ t := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (t / π))
  have ht0 : (m : ℝ) * π < t := lt_of_le_of_ne ht0_le (fun heq => ht ⟨m, heq⟩)
  have ht1 : t < ((m + 1 : ℤ) : ℝ) * π := by
    have := Int.lt_floor_add_one (t / π)
    have h1 : t < ((m : ℝ) + 1) * π := (div_lt_iff₀ Real.pi_pos).mp this
    simpa [Int.cast_add, Int.cast_one] using h1
  rw [phiStar_on_int_interval c m ht0_le (le_of_lt ht1),
    (hasDerivAt_phiStar_int_Ioo c m ht0 ht1).deriv]
  set α : ℝ := π * c / 2 - c * (t - (m : ℝ) * π)
  have hpow : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rcases Int.even_or_odd m with h | h <;> simp [h.neg_one_zpow]
  have hc_ne : c ≠ 0 := ne_of_gt hc0
  have hdiv : -c * (-1 : ℝ) ^ m * Real.cos α / c = -((-1 : ℝ) ^ m * Real.cos α) := by
    field_simp [hc_ne]
  rw [hdiv, neg_sq, mul_pow, mul_pow, hpow, one_mul, one_mul]
  exact Real.sin_sq_add_cos_sq α

lemma absolutelyContinuous_phiStar_interval (c : ℝ) (k : ℕ) :
    AbsolutelyContinuousOnInterval (phiStar c) ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) := by
  -- On [kπ, (k+1)π], phiStar c agrees with a C^1 (hence Lipschitz) function!
  have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun t => (-1 : ℝ) ^ k * Real.sin (π * c / 2 - c * (t - (k : ℝ) * π))
  have hg_lip : LipschitzWith (Real.toNNReal |c|) g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [g, Real.dist_eq]
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hsin := Real.lipschitzWith_sin.dist_le_mul
      (π * c / 2 - c * (x - (k : ℝ) * π)) (π * c / 2 - c * (y - (k : ℝ) * π))
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hsin
    have hsub : (π * c / 2 - c * (x - (k : ℝ) * π)) - (π * c / 2 - c * (y - (k : ℝ) * π)) =
        -(c * (x - y)) := by ring
    rw [hsub, abs_neg, abs_mul] at hsin
    have hcoe : (Real.toNNReal |c| : ℝ) = |c| := Real.coe_toNNReal _ (abs_nonneg c)
    rw [hcoe]
    exact hsin
  have hlipOn : LipschitzOnWith (Real.toNNReal |c|) (phiStar c) (uIcc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) := by
    rw [uIcc_of_le hle]
    intro x hx y hy
    rw [phiStar_on_interval c k hx.1 hx.2, phiStar_on_interval c k hy.1 hy.2]
    exact hg_lip x y
  exact hlipOn.absolutelyContinuousOnInterval

/-! ### Per-interval dual witness `(r_k, a_k, b_k)` and its exact ODE -/

/-- Dual radial envelope on `[kπ, (k+1)π]`. -/
def r_k (c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  c * I_k c k (t - (k : ℝ) * π) / (Real.cos (π * c / 2 - c * (t - (k : ℝ) * π))) ^ 2

/-- Dual amplitude component `a_k` on `[kπ, (k+1)π]`. -/
def a_k (c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * r_k c k t * Real.sin (π * c / 2 - c * (t - (k : ℝ) * π))

/-- Dual derivative component `b_k` on `[kπ, (k+1)π]`. -/
def b_k (c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  -((-1 : ℝ) ^ k) * r_k c k t * Real.cos (π * c / 2 - c * (t - (k : ℝ) * π))

lemma cos_alpha_k_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) * π ≤ t) (ht1 : t ≤ ((k + 1 : ℕ) : ℝ) * π) :
    0 < Real.cos (π * c / 2 - c * (t - (k : ℝ) * π)) := by
  apply Real.cos_pos_of_mem_Ioo
  have hpi : ((k + 1 : ℕ) : ℝ) * π = (k : ℝ) * π + π := by push_cast; ring
  constructor <;> nlinarith [Real.pi_pos]

lemma r_k_nonneg {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) * π ≤ t) (ht1 : t ≤ ((k + 1 : ℕ) : ℝ) * π) :
    0 ≤ r_k c k t := by
  unfold r_k
  have hu0 : 0 ≤ t - (k : ℝ) * π := by linarith
  have hu1 : t - (k : ℝ) * π ≤ π := by push_cast at ht1; linarith
  exact div_nonneg (mul_nonneg (le_of_lt hc0) (I_k_nonneg hc0 hc1 k hu0 hu1)) (sq_nonneg _)

lemma b_k_eq_simple {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) * π ≤ t) (ht1 : t ≤ ((k + 1 : ℕ) : ℝ) * π) :
    b_k c k t = -((-1 : ℝ) ^ k) * c * I_k c k (t - (k : ℝ) * π) /
      Real.cos (π * c / 2 - c * (t - (k : ℝ) * π)) := by
  unfold b_k r_k
  have hcos : Real.cos (π * c / 2 - c * (t - (k : ℝ) * π)) ≠ 0 :=
    ne_of_gt (cos_alpha_k_pos hc0 hc1 k ht0 ht1)
  field_simp [hcos]

lemma b_k_left_endpoint {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    b_k c k ((k : ℝ) * π) = if k = 0 then -(c / 2) else 0 := by
  have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
  rw [b_k_eq_simple hc0 hc1 k le_rfl hle, sub_self, mul_zero, sub_zero, I_k_zero hc0 hc1 k]
  have hcos : Real.cos (π * c / 2) ≠ 0 := ne_of_gt (cos_pi_mul_div_two_pos hc0 hc1)
  split_ifs with hk
  · subst hk
    simp only [pow_zero]
    have hcos' : Real.cos (c * π / 2) ≠ 0 := by rw [mul_comm]; exact hcos
    field_simp [hcos']
  · simp

lemma b_k_right_endpoint {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    b_k c k (((k + 1 : ℕ) : ℝ) * π) = 0 := by
  have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
  rw [b_k_eq_simple hc0 hc1 k hle le_rfl]
  have hsub : ((k + 1 : ℕ) : ℝ) * π - (k : ℝ) * π = π := by push_cast; ring
  rw [hsub, I_k_pi, mul_zero, zero_div]

/-- Exact derivative of `b_k c k` on `[kπ, (k+1)π]`: `b_k' = c * (a_k + nu c)`. -/
lemma hasDerivAt_b_k {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) {t : ℝ}
    (ht0 : (k : ℝ) * π ≤ t) (ht1 : t ≤ ((k + 1 : ℕ) : ℝ) * π) :
    HasDerivAt (b_k c k) (c * (a_k c k t + nu c t)) t := by
  have hcos_pos : 0 < Real.cos (π * c / 2 - c * (t - (k : ℝ) * π)) :=
    cos_alpha_k_pos hc0 hc1 k ht0 ht1
  have hcos_ne : Real.cos (π * c / 2 - c * (t - (k : ℝ) * π)) ≠ 0 := ne_of_gt hcos_pos
  -- First compute HasDerivAt of s ↦ I_k c k (s - k*π)
  let integrand : ℝ → ℝ := fun s => Real.cos (π * c / 2 - c * (s - (k : ℝ) * π)) * nu c s
  have hint_cont : Continuous integrand :=
    (Real.continuous_cos.comp
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).mul
      (continuous_nu hc0 hc1)
  have hI_eq : (fun s : ℝ => I_k c k (s - (k : ℝ) * π)) =
      fun s : ℝ => -((-1 : ℝ) ^ k) * ∫ τ in (((k + 1 : ℕ) : ℝ) * π)..s, integrand τ := by
    ext s
    unfold I_k
    have hadd : (k : ℝ) * π + (s - (k : ℝ) * π) = s := by ring
    rw [hadd, intervalIntegral.integral_symm (((k + 1 : ℕ) : ℝ) * π) s]
    ring
  have hI_deriv : HasDerivAt (fun s : ℝ => I_k c k (s - (k : ℝ) * π))
      (-((-1 : ℝ) ^ k) * integrand t) t := by
    rw [hI_eq]
    have hftc : HasDerivAt (fun s : ℝ => ∫ τ in (((k + 1 : ℕ) : ℝ) * π)..s, integrand τ)
        (integrand t) t :=
      intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable _ _)
        hint_cont.stronglyMeasurable.stronglyMeasurableAtFilter hint_cont.continuousAt
    exact hftc.const_mul (-((-1 : ℝ) ^ k))
  -- Derivative of cos(π c / 2 - c (s - k π)) is c * sin(π c / 2 - c (s - k π))
  have hα_deriv : HasDerivAt (fun s : ℝ => π * c / 2 - c * (s - (k : ℝ) * π)) (-c) t := by
    have h1 : HasDerivAt (fun s : ℝ => s - (k : ℝ) * π) 1 t := (hasDerivAt_id t).sub_const _
    simpa using (h1.const_mul c).const_sub (π * c / 2)
  have hcos_deriv : HasDerivAt (fun s : ℝ => Real.cos (π * c / 2 - c * (s - (k : ℝ) * π)))
      (c * Real.sin (π * c / 2 - c * (t - (k : ℝ) * π))) t :=
    ((Real.hasDerivAt_cos _).comp t hα_deriv).congr_deriv (by ring)
  -- On a neighborhood of t, cos > 0 so b_k = -(-1)^k * c * I_k / cos
  have hnhds : ∀ᶠ s in 𝓝 t, Real.cos (π * c / 2 - c * (s - (k : ℝ) * π)) ≠ 0 := by
    have hcont : Continuous (fun s : ℝ => Real.cos (π * c / 2 - c * (s - (k : ℝ) * π))) :=
      Real.continuous_cos.comp
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
    exact (isOpen_ne.preimage hcont).mem_nhds hcos_ne
  have hb_eq : b_k c k =ᶠ[𝓝 t] fun s =>
      (-((-1 : ℝ) ^ k) * c * I_k c k (s - (k : ℝ) * π)) /
        Real.cos (π * c / 2 - c * (s - (k : ℝ) * π)) := by
    filter_upwards [hnhds] with s hs
    unfold b_k r_k
    field_simp [hs]
  have hnum_deriv : HasDerivAt (fun s : ℝ => -((-1 : ℝ) ^ k) * c * I_k c k (s - (k : ℝ) * π))
      ((-((-1 : ℝ) ^ k) * c) * (-((-1 : ℝ) ^ k) * integrand t)) t :=
    hI_deriv.const_mul (-((-1 : ℝ) ^ k) * c)
  have hquot := (hnum_deriv.div hcos_deriv hcos_ne).congr_of_eventuallyEq hb_eq
  refine hquot.congr_deriv ?_
  unfold a_k r_k
  dsimp only [integrand]
  set α : ℝ := π * c / 2 - c * (t - (k : ℝ) * π)
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have h1 : -((-1 : ℝ) ^ k) * c * (-((-1 : ℝ) ^ k) * (Real.cos α * nu c t)) = c * Real.cos α * nu c t := by
    linear_combination c * Real.cos α * nu c t * hpow
  rw [h1]
  field_simp [hcos_ne]
  ring

lemma continuousOn_b_k {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    ContinuousOn (b_k c k) (Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) := fun t ht =>
  (hasDerivAt_b_k hc0 hc1 k ht.1 ht.2).continuousAt.continuousWithinAt

lemma continuousOn_a_k {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    ContinuousOn (a_k c k) (Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) := by
  have hI_cont : Continuous (fun t : ℝ => I_k c k (t - (k : ℝ) * π)) := by
    have hI_eq : (fun t : ℝ => I_k c k (t - (k : ℝ) * π)) =
        fun t : ℝ => -((-1 : ℝ) ^ k) * ∫ τ in (((k + 1 : ℕ) : ℝ) * π)..t,
          Real.cos (π * c / 2 - c * (τ - (k : ℝ) * π)) * nu c τ := by
      ext t; unfold I_k
      have hadd : (k : ℝ) * π + (t - (k : ℝ) * π) = t := by ring
      rw [hadd, intervalIntegral.integral_symm (((k + 1 : ℕ) : ℝ) * π) t]; ring
    rw [hI_eq]
    have hint_cont : Continuous (fun τ : ℝ =>
        Real.cos (π * c / 2 - c * (τ - (k : ℝ) * π)) * nu c τ) :=
      (Real.continuous_cos.comp
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).mul
        (continuous_nu hc0 hc1)
    exact continuous_const.mul
      (intervalIntegral.continuous_primitive (fun a b => hint_cont.intervalIntegrable a b) _)
  unfold a_k r_k
  have hdiv : ContinuousOn
      (fun t : ℝ => c * I_k c k (t - (k : ℝ) * π) / Real.cos (π * c / 2 - c * (t - (k : ℝ) * π)) ^ 2)
      (Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) :=
    (continuousOn_const.mul hI_cont.continuousOn).div
      ((Real.continuous_cos.comp
        (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).pow 2).continuousOn
      fun t ht => pow_ne_zero 2 (ne_of_gt (cos_alpha_k_pos hc0 hc1 k ht.1 ht.2))
  exact (continuousOn_const.mul hdiv).mul
    (Real.continuous_sin.comp
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn

lemma absolutelyContinuous_b_k {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) :
    AbsolutelyContinuousOnInterval (b_k c k) ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) := by
  have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
  -- b_k is differentiable on the compact interval with continuous derivative c * (a_k + nu c),
  -- hence Lipschitz on [kπ, (k+1)π], hence absolutely continuous!
  have hderiv_cont : ContinuousOn (fun t => c * (a_k c k t + nu c t))
      (Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) :=
    continuousOn_const.mul ((continuousOn_a_k hc0 hc1 k).add (continuous_nu hc0 hc1).continuousOn)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
  have hM0 : 0 ≤ M :=
    le_trans (norm_nonneg _) (hM ((k : ℝ) * π) ⟨le_rfl, hle⟩)
  have hlip : LipschitzOnWith (Real.toNNReal M) (b_k c k) (Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal M hM0]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hcont_xy : ContinuousOn (b_k c k) (Icc x y) :=
        (continuousOn_b_k hc0 hc1 k).mono (Icc_subset_Icc hx.1 hy.2)
      have hdiff_xy : ∀ z ∈ Ioo x y, HasDerivAt (b_k c k) (c * (a_k c k z + nu c z)) z := fun z hz =>
        hasDerivAt_b_k hc0 hc1 k (le_trans hx.1 (le_of_lt hz.1)) (le_trans (le_of_lt hz.2) hy.2)
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (b_k c k)
        (fun z => c * (a_k c k z + nu c z)) hxy hcont_xy hdiff_xy
      have hdiff : b_k c k y - b_k c k x = (c * (a_k c k z + nu c z)) * (y - x) := by
        have hne : y - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hxy)
        field_simp [hne] at hslope
        linarith
      have hMz : |c * (a_k c k z + nu c z)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM z ⟨le_trans hx.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hy.2⟩
      rw [abs_sub_comm, hdiff, abs_mul, abs_sub_comm y x]
      exact mul_le_mul_of_nonneg_right hMz (abs_nonneg _)
    · simp
    · have hcont_yx : ContinuousOn (b_k c k) (Icc y x) :=
        (continuousOn_b_k hc0 hc1 k).mono (Icc_subset_Icc hy.1 hx.2)
      have hdiff_yx : ∀ z ∈ Ioo y x, HasDerivAt (b_k c k) (c * (a_k c k z + nu c z)) z := fun z hz =>
        hasDerivAt_b_k hc0 hc1 k (le_trans hy.1 (le_of_lt hz.1)) (le_trans (le_of_lt hz.2) hx.2)
      obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope (b_k c k)
        (fun z => c * (a_k c k z + nu c z)) hyx hcont_yx hdiff_yx
      have hdiff : b_k c k x - b_k c k y = (c * (a_k c k z + nu c z)) * (x - y) := by
        have hne : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hyx)
        field_simp [hne] at hslope
        linarith
      have hMz : |c * (a_k c k z + nu c z)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM z ⟨le_trans hy.1 (le_of_lt hz.1), le_trans (le_of_lt hz.2) hx.2⟩
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right hMz (abs_nonneg _)
  rw [← uIcc_of_le hle] at hlip
  exact hlip.absolutelyContinuousOnInterval

/-! ### Finite-`N` Integration by Parts Identity -/

/-- One-interval integration by parts on `[kπ, (k+1)π]`. -/
lemma dual_ibp_interval {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (k : ℕ) {φ : ℝ → ℝ}
    (hφ : AbsolutelyContinuousOnInterval φ ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) :
    ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
        (a_k c k t * φ t + (1 / c) * b_k c k t * deriv φ t) =
      (if k = 0 then (1 / 2) * φ 0 else 0) -
        ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), nu c t * φ t := by
  have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
  have hb_ac := absolutelyContinuous_b_k hc0 hc1 k
  have hibp := hb_ac.integral_mul_deriv_eq_deriv_mul hφ
  -- Simplify endpoints in hibp
  rw [b_k_right_endpoint hc0 hc1 k, b_k_left_endpoint hc0 hc1 k, zero_mul, zero_sub] at hibp
  -- Replace deriv (b_k c k) with c * (a_k + nu c) on [kπ, (k+1)π]
  have hderiv_eq : ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), deriv (b_k c k) t * φ t =
      c * ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), (a_k c k t * φ t + nu c t * φ t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hle] at ht
    dsimp only
    rw [(hasDerivAt_b_k hc0 hc1 k ht.1 ht.2).deriv]
    ring
  rw [hderiv_eq] at hibp
  have hφ_cont : ContinuousOn φ (uIcc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) := hφ.continuousOn
  have ha_int : IntervalIntegrable (fun t => a_k c k t * φ t) volume
      ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
    ((continuousOn_a_k hc0 hc1 k).mono (by rw [uIcc_of_le hle])).mul hφ_cont |>.intervalIntegrable
  have hnu_int : IntervalIntegrable (fun t => nu c t * φ t) volume
      ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
    ((continuous_nu hc0 hc1).continuousOn.mul hφ_cont).intervalIntegrable
  have hbφ'_int : IntervalIntegrable (fun t => (1 / c) * b_k c k t * deriv φ t) volume
      ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) := by
    have h1 : IntervalIntegrable (fun t => b_k c k t * deriv φ t) volume
        ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
      hφ.intervalIntegrable_deriv.continuousOn_mul hb_ac.continuousOn
    have heq : (fun t => (1 / c) * b_k c k t * deriv φ t) = fun t => (1 / c) * (b_k c k t * deriv φ t) := by
      ext t; ring
    rw [heq]
    exact h1.const_mul (1 / c)
  rw [intervalIntegral.integral_add ha_int hnu_int] at hibp
  rw [intervalIntegral.integral_add ha_int hbφ'_int]
  have hmul : ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), (1 / c) * b_k c k t * deriv φ t =
      (1 / c) * ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), b_k c k t * deriv φ t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [hmul, hibp]
  have hc_ne : c ≠ 0 := ne_of_gt hc0
  split_ifs with hk
  · subst hk; simp; field_simp [hc_ne]; ring
  · field_simp [hc_ne]; ring

/-- Half-line telescoping identity on `[0, Nπ]` for `N ≥ 1`. -/
lemma dual_ibp_half {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {N : ℕ} (hN : 1 ≤ N) {φ : ℝ → ℝ}
    (hφ : ∀ k < N, AbsolutelyContinuousOnInterval φ ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) :
    ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
        (a_k c k t * φ t + (1 / c) * b_k c k t * deriv φ t) =
      (1 / 2) * φ 0 - ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * φ t := by
  have hsum :
      ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
          (a_k c k t * φ t + (1 / c) * b_k c k t * deriv φ t) =
      ∑ k ∈ Finset.range N,
          ((if k = 0 then (1 / 2) * φ 0 else 0) -
            ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), nu c t * φ t) := by
    apply Finset.sum_congr rfl
    intro k hk
    exact dual_ibp_interval hc0 hc1 k (hφ k (Finset.mem_range.mp hk))
  rw [hsum, Finset.sum_sub_distrib]
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hfirst : ∑ k ∈ Finset.range N, (if k = 0 then (1 / 2) * φ 0 else 0) = (1 / 2) * φ 0 := by
    rw [Finset.sum_ite_eq' (Finset.range N) 0 (fun _ => (1 / 2) * φ 0)]
    simp [h0_mem]
  have hsecond : ∑ k ∈ Finset.range N,
      ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), nu c t * φ t =
      ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * φ t := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun t => nu c t * φ t) (a := fun k : ℕ => (k : ℝ) * π) (n := N)
      (fun k hk => ((continuous_nu hc0 hc1).continuousOn.mul (hφ k hk).continuousOn).intervalIntegrable)
    simpa using hsplit
  rw [hfirst, hsecond]

/-- Exact evaluation on `phiStar c`: for every `N ≥ 1`,
`2 * ∑_{k=0}^{N-1} ∫_{kπ}^{(k+1)π} r_k(t) dt = sin(πc/2) - ∫_{-Nπ}^{Nπ} nu c t * phiStar c t dt`. -/
lemma dual_identity_phiStar {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {N : ℕ} (hN : 1 ≤ N) :
    2 * ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), r_k c k t =
      Real.sin (π * c / 2) -
        ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c t := by
  have hhalf := dual_ibp_half hc0 hc1 hN (φ := phiStar c)
    (fun k _ => absolutelyContinuous_phiStar_interval c k)
  -- On every (kπ, (k+1)π), a_k * phiStar + (1/c) * b_k * deriv phiStar = r_k!
  have halign : ∀ k : ℕ,
      ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
          (a_k c k t * phiStar c t + (1 / c) * b_k c k t * deriv (phiStar c) t) =
      ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), r_k c k t := by
    intro k
    have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
    apply intervalIntegral.integral_congr_ae
    have hae : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) * π := by
      rw [ae_iff]; simp
    filter_upwards [hae] with t hne ht
    rw [uIoc_of_le hle] at ht
    have ht1 : t < ((k + 1 : ℕ) : ℝ) * π := lt_of_le_of_ne ht.2 hne
    rw [phiStar_on_interval c k (le_of_lt ht.1) ht.2, (hasDerivAt_phiStar_Ioo c k ht.1 ht1).deriv]
    unfold a_k b_k
    set α : ℝ := π * c / 2 - c * (t - (k : ℝ) * π)
    have hc_ne : c ≠ 0 := ne_of_gt hc0
    have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hcs := Real.sin_sq_add_cos_sq α
    have h1 : (-1 : ℝ) ^ k * r_k c k t * Real.sin α * ((-1 : ℝ) ^ k * Real.sin α) =
        r_k c k t * Real.sin α ^ 2 := by
      linear_combination r_k c k t * Real.sin α ^ 2 * hpow
    have h2 : 1 / c * (-((-1 : ℝ) ^ k) * r_k c k t * Real.cos α) * (-c * (-1 : ℝ) ^ k * Real.cos α) =
        r_k c k t * Real.cos α ^ 2 := by
      have hc1 : 1 / c * c = 1 := by field_simp [hc_ne]
      calc 1 / c * (-((-1 : ℝ) ^ k) * r_k c k t * Real.cos α) * (-c * (-1 : ℝ) ^ k * Real.cos α)
          = (1 / c * c) * (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (r_k c k t * Real.cos α ^ 2)) := by ring
        _ = r_k c k t * Real.cos α ^ 2 := by rw [hc1, hpow, one_mul, one_mul]
    rw [h1, h2]
    linear_combination r_k c k t * hcs
  have hsum_eq : ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), r_k c k t =
      (1 / 2) * Real.sin (π * c / 2) - ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * phiStar c t := by
    rw [← phiStar_zero c, ← hhalf]
    exact Finset.sum_congr rfl fun k _ => (halign k).symm
  -- By evenness of nu c * phiStar c, ∫_{-Nπ}^{Nπ} = 2 * ∫_0^{Nπ}
  have heven_int : ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c t =
      2 * ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * phiStar c t := by
    have hcont : Continuous (fun t => nu c t * phiStar c t) :=
      (continuous_nu hc0 hc1).mul
        (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_cos)))
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-((N : ℝ) * π)) 0)
      (hcont.intervalIntegrable (μ := volume) 0 ((N : ℝ) * π))
    have hneg : ∫ t in (-((N : ℝ) * π))..(0 : ℝ), nu c t * phiStar c t =
        ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * phiStar c t := by
      have hc := intervalIntegral.integral_comp_neg (f := fun t => nu c t * phiStar c t)
        (a := 0) (b := (N : ℝ) * π)
      simp only [neg_zero] at hc
      have hfn : ∀ t : ℝ, nu c (-t) * phiStar c (-t) = nu c t * phiStar c t := fun t => by
        rw [nu_even, phiStar_even]
      simp_rw [hfn] at hc
      exact hc.symm
    rw [← hsplit, hneg]; ring
  rw [hsum_eq, heven_int]
  ring

/-- Finite-`N` upper bound for any `c`-spherical-Lipschitz function `φ`. -/
lemma dual_upper_bound_finite {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {N : ℕ} (hN : 1 ≤ N)
    {φ : ℝ → ℝ}
    (hφ_ac : ∀ k < N, AbsolutelyContinuousOnInterval φ ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π))
    (hφ_ac_neg : ∀ k < N, AbsolutelyContinuousOnInterval (fun t => φ (-t)) ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π))
    (hspeed : ∀ᵐ t ∂volume, φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1) :
    φ 0 - ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * φ t ≤
      2 * ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), r_k c k t := by
  -- Helper: Cauchy-Schwarz on a single interval [kπ, (k+1)π]
  have hcs_int : ∀ (ψ : ℝ → ℝ) (k : ℕ),
      AbsolutelyContinuousOnInterval ψ ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) →
      (∀ᵐ t ∂volume, ψ t ^ 2 + (deriv ψ t / c) ^ 2 ≤ 1) →
      ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π),
          (a_k c k t * ψ t + (1 / c) * b_k c k t * deriv ψ t) ≤
        ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), r_k c k t := by
    intro ψ k hψ hsp
    have hle : (k : ℝ) * π ≤ ((k + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
    have hlhs_int : IntervalIntegrable (fun t => a_k c k t * ψ t + (1 / c) * b_k c k t * deriv ψ t)
        volume ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) := by
      have ha : IntervalIntegrable (fun t => a_k c k t * ψ t) volume ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
        (((continuousOn_a_k hc0 hc1 k).mono (by rw [uIcc_of_le hle])).mul hψ.continuousOn).intervalIntegrable
      have hb : IntervalIntegrable (fun t => (1 / c) * b_k c k t * deriv ψ t) volume ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) := by
        have h1 := hψ.intervalIntegrable_deriv.continuousOn_mul (absolutelyContinuous_b_k hc0 hc1 k).continuousOn
        have heq : (fun t => (1 / c) * b_k c k t * deriv ψ t) = fun t => (1 / c) * (b_k c k t * deriv ψ t) := by ext t; ring
        rw [heq]; exact h1.const_mul (1 / c)
      exact ha.add hb
    have hrhs_int : IntervalIntegrable (r_k c k) volume ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) := by
      -- r_k = a_k * phiStar + (1/c) * b_k * deriv phiStar is continuous on [kπ, (k+1)π]!
      have hcont_r : ContinuousOn (r_k c k) (Icc ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) := by
        have hI_cont : Continuous (fun t : ℝ => I_k c k (t - (k : ℝ) * π)) := by
          have hI_eq : (fun t : ℝ => I_k c k (t - (k : ℝ) * π)) =
              fun t : ℝ => -((-1 : ℝ) ^ k) * ∫ τ in (((k + 1 : ℕ) : ℝ) * π)..t,
                Real.cos (π * c / 2 - c * (τ - (k : ℝ) * π)) * nu c τ := by
            ext t; unfold I_k
            have hadd : (k : ℝ) * π + (t - (k : ℝ) * π) = t := by ring
            rw [hadd, intervalIntegral.integral_symm (((k + 1 : ℕ) : ℝ) * π) t]; ring
          rw [hI_eq]
          have hint_cont : Continuous (fun τ : ℝ =>
              Real.cos (π * c / 2 - c * (τ - (k : ℝ) * π)) * nu c τ) :=
            (Real.continuous_cos.comp
              (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).mul
              (continuous_nu hc0 hc1)
          exact continuous_const.mul
            (intervalIntegral.continuous_primitive (fun a b => hint_cont.intervalIntegrable a b) _)
        unfold r_k
        exact (continuousOn_const.mul hI_cont.continuousOn).div
          ((Real.continuous_cos.comp
            (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))).pow 2).continuousOn
          fun t ht => pow_ne_zero 2 (ne_of_gt (cos_alpha_k_pos hc0 hc1 k ht.1 ht.2))
      exact (hcont_r.mono (by rw [uIcc_of_le hle])).intervalIntegrable
    apply intervalIntegral.integral_mono_ae_restrict hle hlhs_int hrhs_int
    filter_upwards [ae_restrict_of_ae hsp, ae_restrict_mem measurableSet_Icc] with t ht_sp ht_mem
    have hr_nn : 0 ≤ r_k c k t := r_k_nonneg hc0 hc1 k ht_mem.1 ht_mem.2
    -- Elementary Cauchy-Schwarz: a*x + b*y ≤ r when a^2 + b^2 = r^2, r ≥ 0, x^2 + y^2 ≤ 1
    have hsq_ab : a_k c k t ^ 2 + b_k c k t ^ 2 = r_k c k t ^ 2 := by
      unfold a_k b_k
      have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have hcs := Real.sin_sq_add_cos_sq (π * c / 2 - c * (t - (k : ℝ) * π))
      have hpow2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [sq]; exact hpow
      calc ((-1 : ℝ) ^ k * r_k c k t * Real.sin (π * c / 2 - c * (t - (k : ℝ) * π))) ^ 2 +
            (-((-1 : ℝ) ^ k) * r_k c k t * Real.cos (π * c / 2 - c * (t - (k : ℝ) * π))) ^ 2
          = ((-1 : ℝ) ^ k) ^ 2 * r_k c k t ^ 2 *
              (Real.sin (π * c / 2 - c * (t - (k : ℝ) * π)) ^ 2 +
                Real.cos (π * c / 2 - c * (t - (k : ℝ) * π)) ^ 2) := by ring
        _ = r_k c k t ^ 2 := by rw [hpow2, hcs]; ring
    set x : ℝ := ψ t
    set y : ℝ := deriv ψ t / c
    have hlhs_eq : a_k c k t * ψ t + (1 / c) * b_k c k t * deriv ψ t = a_k c k t * x + b_k c k t * y := by
      simp only [x, y]; ring
    rw [hlhs_eq]
    have hcs_sq : (a_k c k t * x + b_k c k t * y) ^ 2 ≤ r_k c k t ^ 2 := by
      have hlag : (a_k c k t * x + b_k c k t * y) ^ 2 + (a_k c k t * y - b_k c k t * x) ^ 2 =
          (a_k c k t ^ 2 + b_k c k t ^ 2) * (x ^ 2 + y ^ 2) := by ring
      have h1 : (a_k c k t * x + b_k c k t * y) ^ 2 ≤ (a_k c k t ^ 2 + b_k c k t ^ 2) * (x ^ 2 + y ^ 2) := by
        nlinarith [sq_nonneg (a_k c k t * y - b_k c k t * x)]
      rw [hsq_ab] at h1
      nlinarith [sq_nonneg (r_k c k t)]
    nlinarith [sq_nonneg (a_k c k t * x + b_k c k t * y - r_k c k t)]
  -- Speed bound for t ↦ φ(-t)
  have hspeed_neg : ∀ᵐ t ∂volume, (fun s => φ (-s)) t ^ 2 + (deriv (fun s => φ (-s)) t / c) ^ 2 ≤ 1 := by
    have hmp := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hspeed
    filter_upwards [hmp] with t ht
    have hderiv_neg : deriv (fun s => φ (-s)) t = -deriv φ (-t) := by
      simpa using deriv_comp_neg φ t
    rw [hderiv_neg, neg_div, neg_sq]
    exact ht
  have hpos := dual_ibp_half hc0 hc1 hN hφ_ac
  have hneg := dual_ibp_half hc0 hc1 hN hφ_ac_neg
  have hbound_pos : (1 / 2) * φ 0 - ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * φ t ≤
      ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), r_k c k t := by
    rw [← hpos]
    exact Finset.sum_le_sum fun k hk => hcs_int φ k (hφ_ac k (Finset.mem_range.mp hk)) hspeed
  have hbound_neg : (1 / 2) * φ 0 - ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * φ (-t) ≤
      ∑ k ∈ Finset.range N, ∫ t in ((k : ℝ) * π)..(((k + 1 : ℕ) : ℝ) * π), r_k c k t := by
    have h0 : (fun s => φ (-s)) 0 = φ 0 := by simp
    rw [← h0, ← hneg]
    exact Finset.sum_le_sum fun k hk => hcs_int (fun s => φ (-s)) k (hφ_ac_neg k (Finset.mem_range.mp hk)) hspeed_neg
  -- Combine ∫_0^{Nπ} nu(t) φ(-t) dt = ∫_{-Nπ}^0 nu(t) φ(t) dt
  have hneg_int : ∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * φ (-t) =
      ∫ t in (-((N : ℝ) * π))..(0 : ℝ), nu c t * φ t := by
    have hc := intervalIntegral.integral_comp_neg (f := fun t => nu c t * φ t)
      (a := 0) (b := (N : ℝ) * π)
    simp only [neg_zero] at hc
    have hfn : ∀ t : ℝ, nu c (-t) * φ (-t) = nu c t * φ (-t) := fun t => by rw [nu_even]
    simp_rw [hfn] at hc
    exact hc
  have hsplit : (∫ t in (-((N : ℝ) * π))..(0 : ℝ), nu c t * φ t) +
      (∫ t in (0 : ℝ)..((N : ℝ) * π), nu c t * φ t) =
      ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * φ t := by
    have hint_iter : ∀ (ψ : ℝ → ℝ) (m : ℕ),
        (∀ k < m, AbsolutelyContinuousOnInterval ψ ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) →
        IntervalIntegrable (fun t => nu c t * ψ t) volume 0 ((m : ℝ) * π) := by
      intro ψ m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hprev := ih (fun k hk => hm k (Nat.lt_succ_of_lt hk))
        have hstep : IntervalIntegrable (fun t => nu c t * ψ t) volume
            ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π) :=
          ((continuous_nu hc0 hc1).continuousOn.mul (hm m (Nat.lt_succ_self m)).continuousOn).intervalIntegrable
        exact hprev.trans hstep
    have hint1 : IntervalIntegrable (fun t => nu c t * φ t) volume (-((N : ℝ) * π)) 0 := by
      have hint_neg_iter : ∀ m : ℕ,
          (∀ k < m, AbsolutelyContinuousOnInterval (fun t => φ (-t)) ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π)) →
          IntervalIntegrable (fun t => nu c t * φ t) volume (-((m : ℝ) * π)) 0 := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have hprev := ih (fun k hk => hm k (Nat.lt_succ_of_lt hk))
          have hcont_neg : ContinuousOn (fun t => φ (-t)) (Icc ((m : ℝ) * π) (((m + 1 : ℕ) : ℝ) * π)) := by
            have hle_m : (m : ℝ) * π ≤ ((m + 1 : ℕ) : ℝ) * π := by push_cast; linarith [Real.pi_pos]
            have h0 := (hm m (Nat.lt_succ_self m)).continuousOn
            rwa [uIcc_of_le hle_m] at h0
          have hcont_phi : ContinuousOn φ (uIcc (-(((m + 1 : ℕ) : ℝ) * π)) (-((m : ℝ) * π))) := by
            have hle_m : -(((m + 1 : ℕ) : ℝ) * π) ≤ -((m : ℝ) * π) := by push_cast; linarith [Real.pi_pos]
            rw [uIcc_of_le hle_m]
            have hcomp : ContinuousOn ((fun t => φ (-t)) ∘ Neg.neg)
                (Icc (-(((m + 1 : ℕ) : ℝ) * π)) (-((m : ℝ) * π))) :=
              hcont_neg.comp continuous_neg.continuousOn (fun t ht => by
                simp only [Set.mem_Icc] at ht ⊢; constructor <;> linarith)
            exact hcomp.congr fun t _ => by simp [Function.comp]
          have hstep : IntervalIntegrable (fun t => nu c t * φ t) volume
              (-(((m + 1 : ℕ) : ℝ) * π)) (-((m : ℝ) * π)) :=
            ((continuous_nu hc0 hc1).continuousOn.mul hcont_phi).intervalIntegrable
          exact hstep.trans hprev
      exact hint_neg_iter N hφ_ac_neg
    have hint2 : IntervalIntegrable (fun t => nu c t * φ t) volume 0 ((N : ℝ) * π) :=
      hint_iter φ N hφ_ac
    exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  rw [hneg_int] at hbound_neg
  linarith

/-! ### Exact orthogonality `∫_{-Nπ}^{Nπ} nu c t * phiStar c t dt → 0` via geometric cancellation -/

/-- The geometric sum `∑_{m=-N}^{N-1} (-exp(i π x))^m` times `cos(π x / 2)` cancels its pole! -/
lemma geom_sum_cancel (N : ℕ) (x : ℝ) :
    (2 : ℂ) * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * Complex.cos ((π : ℂ) * (x : ℂ) / 2) *
      (∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m)) =
    ((-1 : ℂ) ^ N) * (-2 * I * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))) := by
  set r : ℂ := -Complex.exp (I * (π : ℂ) * (x : ℂ))
  have hr_ne : r ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have h1r : 1 - r = 2 * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * Complex.cos ((π : ℂ) * (x : ℂ) / 2) := by
    simp only [r, sub_neg_eq_add]
    rw [Complex.cos]
    have hexp1 : Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) *
        Complex.exp ((π : ℂ) * (x : ℂ) / 2 * I) = Complex.exp (I * (π : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) *
        Complex.exp (-((π : ℂ) * (x : ℂ) / 2) * I) = 1 := by
      rw [← Complex.exp_add]
      have : I * ((π * x / 2 : ℝ) : ℂ) + -((π : ℂ) * (x : ℂ) / 2) * I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    have : 2 * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) *
        ((Complex.exp ((π : ℂ) * (x : ℂ) / 2 * I) + Complex.exp (-((π : ℂ) * (x : ℂ) / 2) * I)) / 2) =
        Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * Complex.exp ((π : ℂ) * (x : ℂ) / 2 * I) +
          Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * Complex.exp (-((π : ℂ) * (x : ℂ) / 2) * I) := by ring
    rw [this, hexp1, hexp2, add_comm]
  rw [← h1r]
  -- Telescoping sum: (1 - r) * ∑_{m = -N}^{N-1} r^m = r^{-N} - r^N
  have htele : (1 - r) * ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), r ^ m =
      r ^ (-(N : ℤ)) - r ^ (N : ℤ) := by
    induction N with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Ico (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ)) (insert (k : ℤ) (Finset.Ico (-(k : ℤ)) (k : ℤ))) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit]
      have hm1 : (-((k + 1 : ℕ) : ℤ)) ∉ insert (k : ℤ) (Finset.Ico (-(k : ℤ)) (k : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hm2 : (k : ℤ) ∉ Finset.Ico (-(k : ℤ)) (k : ℤ) := by
        simp only [Finset.mem_Ico]; omega
      have hp1 : r * r ^ (-((k + 1 : ℕ) : ℤ)) = r ^ (-(k : ℤ)) := by
        rw [← zpow_one_add₀ hr_ne]; congr 1; omega
      have hp2 : r * r ^ (k : ℤ) = r ^ ((k + 1 : ℕ) : ℤ) := by
        rw [← zpow_one_add₀ hr_ne]; congr 1; omega
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, mul_add, mul_add, ih,
        sub_mul, one_mul, sub_mul, one_mul, hp1, hp2]
      ring
  rw [htele]
  -- Simplify r^{-N} - r^N = (-1)^N * (-2 I sin(N π x))
  have hrN : r ^ (N : ℤ) = (-1 : ℂ) ^ N * Complex.exp ((N : ℂ) * (π : ℂ) * (x : ℂ) * I) := by
    rw [zpow_natCast]
    dsimp only [r]
    rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_natCast_mul]
    congr 2; ring
  have hrnegN : r ^ (-(N : ℤ)) = (-1 : ℂ) ^ N * Complex.exp (-((N : ℂ) * (π : ℂ) * (x : ℂ)) * I) := by
    rw [zpow_neg, hrN, mul_inv, ← Complex.exp_neg]
    have hinv : ((-1 : ℂ) ^ N)⁻¹ = (-1 : ℂ) ^ N :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
    rw [hinv]
    congr 2; ring
  rw [hrnegN, hrN, Complex.sin]
  have hI2 : (I : ℂ) * I = -1 := Complex.I_mul_I
  have h2I : -2 * I * ((Complex.exp (-((N : ℂ) * (π : ℂ) * (x : ℂ)) * I) -
      Complex.exp ((N : ℂ) * (π : ℂ) * (x : ℂ) * I)) * I / 2) =
      Complex.exp (-((N : ℂ) * (π : ℂ) * (x : ℂ)) * I) -
        Complex.exp ((N : ℂ) * (π : ℂ) * (x : ℂ) * I) := by
    linear_combination -(Complex.exp (-((N : ℂ) * (π : ℂ) * (x : ℂ)) * I) -
      Complex.exp ((N : ℂ) * (π : ℂ) * (x : ℂ) * I)) * hI2
  rw [h2I, mul_sub]

/-- Quantitative Riemann–Lebesgue bound via one integration by parts on `[-1, 1]`. -/
lemma norm_integral_mul_sin_le {g g' : ℝ → ℂ} {M₀ M₁ ω : ℝ}
    (hω : 0 < ω) (hM₀_nn : 0 ≤ M₀) (hM₁_nn : 0 ≤ M₁)
    (hderiv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Icc (-1 : ℝ) 1))
    (hM₀ : ∀ x ∈ Icc (-1 : ℝ) 1, ‖g x‖ ≤ M₀)
    (hM₁ : ∀ x ∈ Icc (-1 : ℝ) 1, ‖g' x‖ ≤ M₁) :
    ‖∫ x in (-1 : ℝ)..1, g x * Complex.sin ((ω : ℂ) * (x : ℂ))‖ ≤
      2 * (M₀ + M₁) / ω := by
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hω)
  have hu : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt g (g' x) x := fun x hx =>
    hderiv x (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx)
  have hv : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -Complex.cos ((ω : ℂ) * (t : ℂ)) / (ω : ℂ))
        (Complex.sin ((ω : ℂ) * (x : ℂ))) x := by
    intro x _
    have hlin : HasDerivAt (fun w : ℂ => (ω : ℂ) * w) (ω : ℂ) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).const_mul (ω : ℂ)
    have hcos := ((Complex.hasDerivAt_cos _).comp (x : ℂ) hlin).neg.div_const (ω : ℂ)
    exact hcos.comp_ofReal.congr_deriv (by field_simp [hω_ne])
  have hu' : IntervalIntegrable g' volume (-1) 1 :=
    (hg'_cont.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
  have hv' : IntervalIntegrable (fun x : ℝ => Complex.sin ((ω : ℂ) * (x : ℂ))) volume (-1) 1 :=
    (Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  rw [hibp]
  have hcos_norm : ∀ x : ℝ, ‖-Complex.cos ((ω : ℂ) * (x : ℂ)) / (ω : ℂ)‖ ≤ 1 / ω := by
    intro x
    rw [norm_div, norm_neg]
    have h1 : Complex.cos ((ω : ℂ) * (x : ℂ)) = (Real.cos (ω * x) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.ofReal_mul]
    rw [h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hω]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (le_of_lt hω)
  have hb1 : ‖g 1 * (-Complex.cos ((ω : ℂ) * ((1 : ℝ) : ℂ)) / (ω : ℂ))‖ ≤ M₀ / ω := by
    rw [norm_mul]
    calc ‖g 1‖ * ‖-Complex.cos ((ω : ℂ) * ((1 : ℝ) : ℂ)) / (ω : ℂ)‖
        ≤ M₀ * (1 / ω) := mul_le_mul (hM₀ 1 ⟨by norm_num, le_rfl⟩) (hcos_norm 1) (norm_nonneg _) hM₀_nn
      _ = M₀ / ω := by ring
  have hb2 : ‖g (-1) * (-Complex.cos ((ω : ℂ) * ((-1 : ℝ) : ℂ)) / (ω : ℂ))‖ ≤ M₀ / ω := by
    rw [norm_mul]
    calc ‖g (-1)‖ * ‖-Complex.cos ((ω : ℂ) * ((-1 : ℝ) : ℂ)) / (ω : ℂ)‖
        ≤ M₀ * (1 / ω) := mul_le_mul (hM₀ (-1) ⟨le_rfl, by norm_num⟩) (hcos_norm (-1)) (norm_nonneg _) hM₀_nn
      _ = M₀ / ω := by ring
  have hb3 : ‖∫ x in (-1 : ℝ)..1, g' x * (-Complex.cos ((ω : ℂ) * (x : ℂ)) / (ω : ℂ))‖ ≤ 2 * M₁ / ω := by
    have h1 : ‖∫ x in (-1 : ℝ)..1, g' x * (-Complex.cos ((ω : ℂ) * (x : ℂ)) / (ω : ℂ))‖ ≤
        M₁ / ω * |(1 : ℝ) - (-1)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      rw [norm_mul]
      calc ‖g' x‖ * ‖-Complex.cos ((ω : ℂ) * (x : ℂ)) / (ω : ℂ)‖
          ≤ M₁ * (1 / ω) := mul_le_mul (hM₁ x ⟨le_of_lt hx.1, hx.2⟩) (hcos_norm x) (norm_nonneg _) hM₁_nn
        _ = M₁ / ω := by ring
    have h2 : |(1 : ℝ) - (-1)| = 2 := by norm_num
    rw [h2] at h1
    have h3 : M₁ / ω * 2 = 2 * M₁ / ω := by ring
    linarith
  have hstep1 : ‖g 1 * (-Complex.cos ((ω : ℂ) * ((1 : ℝ) : ℂ)) / (ω : ℂ)) -
      g (-1) * (-Complex.cos ((ω : ℂ) * ((-1 : ℝ) : ℂ)) / (ω : ℂ))‖ ≤ M₀ / ω + M₀ / ω :=
    le_trans (norm_sub_le _ _) (add_le_add hb1 hb2)
  have hstep2 : ‖(g 1 * (-Complex.cos ((ω : ℂ) * ((1 : ℝ) : ℂ)) / (ω : ℂ)) -
      g (-1) * (-Complex.cos ((ω : ℂ) * ((-1 : ℝ) : ℂ)) / (ω : ℂ))) -
      ∫ x in (-1 : ℝ)..1, g' x * (-Complex.cos ((ω : ℂ) * (x : ℂ)) / (ω : ℂ))‖ ≤
      (M₀ / ω + M₀ / ω) + 2 * M₁ / ω :=
    le_trans (norm_sub_le _ _) (add_le_add hstep1 hb3)
  have hring : (M₀ / ω + M₀ / ω) + 2 * M₁ / ω = 2 * (M₀ + M₁) / ω := by ring
  exact hring ▸ hstep2

/-- Orthogonality of `nu c` and every translate `t ↦ phiStar c (t + t₀)` of the extremal wave:
`∫_{-Nπ}^{Nπ} nu c t * phiStar c (t + t₀) dt → 0` as `N → ∞`. -/
theorem tendsto_integral_nu_phiStar_shift_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (t₀ : ℝ) :
    Tendsto (fun N : ℕ => ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c (t + t₀))
      atTop (𝓝 0) := by
  let Q : ℂ → ℂ := fun z =>
    ∫ u in (0 : ℝ)..π, (phiStar c (u + t₀) : ℂ) * Complex.exp (I * z * (u : ℂ))
  let g : ℂ → ℂ := fun z =>
    ((Real.cos (π * c / 2) : ℂ) * Complex.exp (-I * ((π : ℂ) * z / 2)) * Q z) / chiHat c z
  have hcont_ps : Continuous (fun u : ℝ => phiStar c (u + t₀)) :=
    (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_cos))).comp
      (continuous_id.add continuous_const)
  have hQ_diff : Differentiable ℂ Q := by
    intro z₀
    let f : ℂ → ℝ → ℂ := fun z u => (phiStar c (u + t₀) : ℂ) * Complex.exp (I * z * (u : ℂ))
    let f' : ℂ → ℝ → ℂ := fun z u => (phiStar c (u + t₀) : ℂ) * (I * (u : ℂ) * Complex.exp (I * z * (u : ℂ)))
    have hf_cont : ∀ z : ℂ, Continuous (f z) := fun z =>
      (Complex.continuous_ofReal.comp hcont_ps).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hf'_cont : Continuous (f' z₀) :=
      (Complex.continuous_ofReal.comp hcont_ps).mul
        ((continuous_const.mul Complex.continuous_ofReal).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (Metric.ball_mem_nhds z₀ zero_lt_one)
      (F := f) (F' := f') (bound := fun _ => π * Real.exp ((‖z₀‖ + 1) * π))
      (a := 0) (b := π) (x₀ := z₀)
    refine (hmain ?_ ?_ ?_ ?_ ?_ ?_).2.differentiableAt
    · exact Filter.Eventually.of_forall fun z => (hf_cont z).aestronglyMeasurable
    · exact (hf_cont z₀).intervalIntegrable _ _
    · exact hf'_cont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun u hu z hz => ?_
      rw [uIoc_of_le (le_of_lt Real.pi_pos)] at hu
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + 1 := by linarith
      dsimp only [f']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu.1]
      have hexp : ‖Complex.exp (I * z * (u : ℂ))‖ ≤ Real.exp ((‖z₀‖ + 1) * π) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc (I * z * (u : ℂ)).re ≤ ‖I * z * (u : ℂ)‖ := Complex.re_le_norm _
          _ = ‖z‖ * u := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hu.1]
          _ ≤ (‖z₀‖ + 1) * π := mul_le_mul hz_norm hu.2 (le_of_lt hu.1) (by positivity)
      calc |phiStar c (u + t₀)| * (u * ‖Complex.exp (I * z * (u : ℂ))‖)
          ≤ 1 * (π * Real.exp ((‖z₀‖ + 1) * π)) := by
            apply mul_le_mul (abs_phiStar_le_one c (u + t₀))
              (mul_le_mul hu.2 hexp (norm_nonneg _) (le_of_lt Real.pi_pos))
              (mul_nonneg (le_of_lt hu.1) (norm_nonneg _)) zero_le_one
        _ = π * Real.exp ((‖z₀‖ + 1) * π) := one_mul _
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun u _ z _ => by
        dsimp only [f, f']
        have h1 : HasDerivAt (fun w : ℂ => I * w * (u : ℂ)) (I * (u : ℂ)) z := by
          simpa [mul_assoc, mul_comm, mul_left_comm] using
            ((hasDerivAt_id z).const_mul I).mul_const (u : ℂ)
        refine (((Complex.hasDerivAt_exp (I * z * (u : ℂ))).comp z h1).const_mul
          (phiStar c (u + t₀) : ℂ)).congr_deriv ?_
        ring
  have hg_diff : ∀ x ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℂ g (x : ℂ) := by
    intro x hx
    have hnum : DifferentiableAt ℂ (fun z => (Real.cos (π * c / 2) : ℂ) *
        Complex.exp (-I * ((π : ℂ) * z / 2)) * Q z) (x : ℂ) := by
      have he : DifferentiableAt ℂ (fun z => Complex.exp (-I * ((π : ℂ) * z / 2))) (x : ℂ) :=
        Complex.differentiableAt_exp.comp (x : ℂ)
          ((((differentiableAt_id.const_mul (π : ℂ)).div_const 2).const_mul (-I)))
      exact (he.const_mul _).mul (hQ_diff (x : ℂ))
    exact hnum.div (differentiable_chiHat c (x : ℂ))
      (chiHat_ne_zero_half_strip hc0 hc1 (by simp [hx.1]) (by simp [hx.2]) (by simp))
  have hexact : ∀ N : ℕ, 1 ≤ N →
      ((∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c (t + t₀) : ℝ) : ℂ) =
      (((-1 : ℂ) ^ (N + 1) * I) / 2) *
        ∫ x in (-1 : ℝ)..1, g (x : ℂ) * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ)) := by
    intro N hN
    have hleN : -((N : ℝ) * π) ≤ (N : ℝ) * π := by nlinarith [Real.pi_pos]
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ t : ℝ, ((nu c t * phiStar c (t + t₀) : ℝ) : ℂ) =
        (1 / (2 * (π : ℂ))) * ∫ x in (-1 : ℝ)..1,
          F c (x : ℂ) * ((phiStar c (t + t₀) : ℂ) * Complex.exp (I * (t : ℂ) * (x : ℂ))) := by
      intro t
      rw [Complex.ofReal_mul, nu_eq_complex_integral hc0 hc1 t, mul_comm _ (phiStar c (t + t₀) : ℂ),
        ← mul_assoc, mul_comm (phiStar c (t + t₀) : ℂ), mul_assoc, ← intervalIntegral.integral_const_mul]
      exact congrArg ((1 / (2 * (π : ℂ))) * ·) (intervalIntegral.integral_congr fun x _ => by ring)
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul]
    let H : ℝ → ℝ → ℂ := fun t x =>
      F c (x : ℂ) * ((phiStar c (t + t₀) : ℂ) * Complex.exp (I * (t : ℂ) * (x : ℂ)))
    have hH_cont : ContinuousOn (Function.uncurry H) (Icc (-((N : ℝ) * π)) ((N : ℝ) * π) ×ˢ Icc (-1) 1) := by
      have hF : ContinuousOn (fun p : ℝ × ℝ => F c (p.2 : ℂ))
          (Icc (-((N : ℝ) * π)) ((N : ℝ) * π) ×ˢ Icc (-1) 1) :=
        (continuousOn_F_half_strip hc0 hc1).comp
          (Complex.continuous_ofReal.comp continuous_snd).continuousOn
          fun p hp => ⟨hp.2.1, hp.2.2, le_rfl⟩
      have hps : Continuous (fun p : ℝ × ℝ => (phiStar c (p.1 + t₀) : ℂ)) :=
        (Complex.continuous_ofReal.comp hcont_ps).comp continuous_fst
      have hexp : Continuous (fun p : ℝ × ℝ => Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp continuous_snd))
      exact hF.mul (hps.continuousOn.mul hexp.continuousOn)
    have hswap := intervalIntegral_swap_continuousOn hleN (by norm_num : (-1 : ℝ) ≤ 1) hH_cont
    change (1 / (2 * (π : ℂ))) * (∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), ∫ x in (-1 : ℝ)..1, H t x) = _
    rw [hswap]
    have hinner : ∀ x ∈ uIcc (-1 : ℝ) 1,
        (1 / (2 * (π : ℂ))) * (∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), H t x) =
        (((-1 : ℂ) ^ (N + 1) * I) / 2) * (g (x : ℂ) * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))) := by
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
      dsimp only [H]
      rw [intervalIntegral.integral_const_mul]
      have hsplit_t :
          ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π),
            (phiStar c (t + t₀) : ℂ) * Complex.exp (I * (t : ℂ) * (x : ℂ)) =
          (∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), ((-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m)) *
            Q (x : ℂ) := by
        have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (f := fun t : ℝ => (phiStar c (t + t₀) : ℂ) * Complex.exp (I * (t : ℂ) * (x : ℂ)))
          (a := fun j : ℕ => (((j : ℤ) - (N : ℤ) : ℤ) : ℝ) * π) (n := 2 * N)
          (fun j _ => ((Complex.continuous_ofReal.comp hcont_ps).mul
            (Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _)
        have hlo : ((((0 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * π = -((N : ℝ) * π) := by simp
        have hhi : ((((2 * N : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * π = (N : ℝ) * π := by
          push_cast; ring
        rw [hlo, hhi] at hsum_adj
        rw [← hsum_adj, Finset.sum_mul]
        refine Finset.sum_nbij (fun j : ℕ => (j : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
        · intro j₁ _ j₂ _ h; dsimp only at h; omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_Ico] at hm
          refine ⟨(m + (N : ℤ)).toNat, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]; omega
          · dsimp only; omega
        · intro j _
          set m : ℤ := (j : ℤ) - (N : ℤ)
          have hstep : ((((j + 1 : ℕ) : ℤ) - (N : ℤ) : ℤ) : ℝ) * π = (m : ℝ) * π + π := by
            simp only [m]; push_cast; ring
          have hlo_j : (((j : ℤ) - (N : ℤ) : ℤ) : ℝ) * π = (m : ℝ) * π := rfl
          rw [hlo_j, hstep]
          have hshift := intervalIntegral.integral_comp_add_left
            (f := fun t : ℝ => (phiStar c (t + t₀) : ℂ) * Complex.exp (I * (t : ℂ) * (x : ℂ)))
            ((m : ℝ) * π) (a := 0) (b := π)
          rw [add_zero] at hshift
          rw [← hshift]
          unfold Q
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro u _
          dsimp only
          have hps_int : phiStar c ((m : ℝ) * π + u + t₀) = (-1 : ℝ) ^ m * phiStar c (u + t₀) := by
            rw [add_assoc]; exact phiStar_add_int_mul_pi c m (u + t₀)
          rw [hps_int, Complex.ofReal_mul]
          have hpow_z : (((-1 : ℝ) ^ m : ℝ) : ℂ) * Complex.exp (I * (((m : ℝ) * π : ℝ) : ℂ) * (x : ℂ)) =
              (-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m := by
            have hneg1 : (((-1 : ℝ) ^ m : ℝ) : ℂ) = (-1 : ℂ) ^ m := by
              rcases Int.even_or_odd m with hm_ev | hm_odd
              · rw [hm_ev.neg_one_zpow, hm_ev.neg_one_zpow, Complex.ofReal_one]
              · rw [hm_odd.neg_one_zpow, hm_odd.neg_one_zpow, Complex.ofReal_neg, Complex.ofReal_one]
            have hexp_z : Complex.exp (I * (((m : ℝ) * π : ℝ) : ℂ) * (x : ℂ)) =
                (Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m := by
              rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
            rw [hneg1, hexp_z, ← mul_zpow]
            simp
          have hexp_split : Complex.exp (I * (((m : ℝ) * π + u : ℝ) : ℂ) * (x : ℂ)) =
              Complex.exp (I * (((m : ℝ) * π : ℝ) : ℂ) * (x : ℂ)) * Complex.exp (I * (x : ℂ) * (u : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp_split]
          linear_combination ((phiStar c (u + t₀) : ℂ) * Complex.exp (I * (x : ℂ) * (u : ℂ))) * hpow_z
      rw [hsplit_t]
      unfold F
      dsimp only [g]
      have hcancel := geom_sum_cancel N x
      have hexp_inv : Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) *
          Complex.exp (-I * ((π : ℂ) * (x : ℂ) / 2)) = 1 := by
        rw [← Complex.exp_add]
        have : I * ((π * x / 2 : ℝ) : ℂ) + -I * ((π : ℂ) * (x : ℂ) / 2) = 0 := by push_cast; ring
        rw [this, Complex.exp_zero]
      have hchi_ne : chiHat c (x : ℂ) ≠ 0 :=
        chiHat_ne_zero_half_strip hc0 hc1 (by simp [hx.1]) (by simp [hx.2]) (by simp)
      have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
      set S : ℂ := ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m
      set E : ℂ := Complex.exp (-I * ((π : ℂ) * (x : ℂ) / 2))
      set Sn : ℂ := Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))
      have hmul_cancel :
          Complex.cos ((π : ℂ) * (x : ℂ) / 2) * S =
          E * (((-1 : ℂ) ^ (N + 1) * I) * Sn) := by
        have h1 := congrArg (fun w => E * w) hcancel
        have hpow_succ : (-1 : ℂ) ^ (N + 1) = -((-1 : ℂ) ^ N) := by rw [pow_succ]; ring
        have h2 : 2 * (Complex.cos ((π : ℂ) * (x : ℂ) / 2) * S) =
            2 * (E * ((-1 : ℂ) ^ (N + 1) * I * Sn)) := by
          rw [hpow_succ]
          linear_combination h1 - 2 * Complex.cos ((π : ℂ) * (x : ℂ) / 2) * S * hexp_inv
        exact mul_left_cancel₀ two_ne_zero h2
      have hstep : 1 / (2 * (π : ℂ)) * (((π : ℂ) * (Real.cos (π * c / 2) : ℂ) *
          Complex.cos ((π : ℂ) * (x : ℂ) / 2) / chiHat c (x : ℂ)) * (S * Q (x : ℂ))) =
          ((Real.cos (π * c / 2) : ℂ) * Q (x : ℂ) / (2 * chiHat c (x : ℂ))) *
            (Complex.cos ((π : ℂ) * (x : ℂ) / 2) * S) := by
        field_simp [hchi_ne, hpi_ne]
      rw [hstep, hmul_cancel]
      field_simp [hchi_ne]
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hinner,
      intervalIntegral.integral_const_mul]
  have hg_cont : ContinuousOn (fun x : ℝ => g (x : ℂ)) (Icc (-1) 1) := fun x hx =>
    ((hg_diff x hx).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hg'_cont : ContinuousOn (fun x : ℝ => deriv g (x : ℂ)) (Icc (-1) 1) := by
    intro x hx
    have hopen : IsOpen {z : ℂ | chiHat c z ≠ 0} :=
      isOpen_ne.preimage (differentiable_chiHat c).continuous
    have hdiff_on : DifferentiableOn ℂ g {z : ℂ | chiHat c z ≠ 0} := by
      intro z hz
      have hnum : DifferentiableAt ℂ (fun w => (Real.cos (π * c / 2) : ℂ) *
          Complex.exp (-I * ((π : ℂ) * w / 2)) * Q w) z := by
        have he : DifferentiableAt ℂ (fun w => Complex.exp (-I * ((π : ℂ) * w / 2))) z :=
          Complex.differentiableAt_exp.comp z
            ((((differentiableAt_id.const_mul (π : ℂ)).div_const 2).const_mul (-I)))
        exact (he.const_mul _).mul (hQ_diff z)
      exact (hnum.div (differentiable_chiHat c z) hz).differentiableWithinAt
    have hmem : (x : ℂ) ∈ {z : ℂ | chiHat c z ≠ 0} :=
      chiHat_ne_zero_half_strip hc0 hc1 (by simp [hx.1]) (by simp [hx.2]) (by simp)
    have hcont_d : ContinuousAt (deriv g) (x : ℂ) :=
      (hdiff_on.deriv hopen).continuousOn.continuousAt (hopen.mem_nhds hmem)
    exact (hcont_d.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0 ⟨by norm_num, by norm_num⟩)
  have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0 ⟨by norm_num, by norm_num⟩)
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c (t + t₀)| ≤
        (M₀ + M₁) / ((N : ℝ) * π) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNpi_pos : (0 : ℝ) < (N : ℝ) * π := mul_pos hN_pos Real.pi_pos
    have hnorm_int : ‖∫ x in (-1 : ℝ)..1, g (x : ℂ) * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))‖ ≤
        2 * (M₀ + M₁) / ((N : ℝ) * π) := by
      have heq_sin : (fun x : ℝ => g (x : ℂ) * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))) =
          fun x : ℝ => g (x : ℂ) * Complex.sin ((((N : ℝ) * π : ℝ) : ℂ) * (x : ℂ)) := by
        ext x; push_cast; rfl
      rw [heq_sin]
      exact norm_integral_mul_sin_le hNpi_pos hM₀_nn hM₁_nn
        (fun x hx => (hg_diff x hx).hasDerivAt.comp_ofReal) hg'_cont hM₀ hM₁
    have hnorm_eq := congrArg norm (hexact N hN)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Complex.norm_I, Complex.norm_ofNat] at hnorm_eq
    calc |∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c (t + t₀)|
        = 1 / 2 * ‖∫ x in (-1 : ℝ)..1, g (x : ℂ) * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))‖ := hnorm_eq
      _ ≤ 1 / 2 * (2 * (M₀ + M₁) / ((N : ℝ) * π)) := by linarith
      _ = (M₀ + M₁) / ((N : ℝ) * π) := by ring
  have hlim : Tendsto (fun N : ℕ => (M₀ + M₁) / ((N : ℝ) * π)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) * π)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
    have heq : (fun N : ℕ => (M₀ + M₁) / ((N : ℝ) * π)) = fun N : ℕ => (M₀ + M₁) * ((N : ℝ) * π)⁻¹ := by
      ext N; rw [div_eq_mul_inv]
    rw [heq]; simpa using h1.const_mul (M₀ + M₁)
  exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN => by
    rw [Real.norm_eq_abs]; exact hbound N hN⟩) hlim

/-- Orthogonality of `nu c` and the extremal wave `phiStar c`:
`∫_{-Nπ}^{Nπ} nu c t * phiStar c t dt → 0` as `N → ∞`. -/
theorem tendsto_integral_nu_phiStar_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (fun N : ℕ => ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c t)
      atTop (𝓝 0) := by
  simpa using tendsto_integral_nu_phiStar_shift_zero hc0 hc1 0

/-! ### Theorem 1: The Sharp Nonlinear Bohr–Favard Inequality -/

/-- **Theorem 1 (Sharp Nonlinear Bohr–Favard Inequality at `t = 0`)**:
For `c ∈ (0, 1)`, let `φ : ℝ → ℝ` be bounded (`|φ t| ≤ 1`), globally Lipschitz,
satisfying the spherical speed bound `φ(t)^2 + (deriv φ t / c)^2 ≤ 1` a.e.,
and orthogonal to the bandlimited kernel `nu c` (`∫ t, nu c t * φ t = 0`).
Then `φ 0 ≤ sin(π c / 2)`. -/
theorem nonlinear_bohr_favard_zero {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ : ℝ → ℝ} {K : NNReal} (hlip : LipschitzWith K φ)
    (hbdd : ∀ t : ℝ, |φ t| ≤ 1)
    (hspeed : ∀ᵐ t ∂volume, φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1)
    (horth : ∫ t : ℝ, nu c t * φ t = 0) :
    φ 0 ≤ Real.sin (π * c / 2) := by
  have hφ_ac : ∀ k : ℕ, AbsolutelyContinuousOnInterval φ ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
    fun k => (hlip.lipschitzOnWith).absolutelyContinuousOnInterval
  have hφ_ac_neg : ∀ k : ℕ,
      AbsolutelyContinuousOnInterval (fun t => φ (-t)) ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π) :=
    fun k => ((hlip.comp LipschitzWith.id.neg).lipschitzOnWith).absolutelyContinuousOnInterval
  -- For every N ≥ 1, combine dual_upper_bound_finite and dual_identity_phiStar!
  have hN_le : ∀ N : ℕ, 1 ≤ N →
      φ 0 - ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * φ t ≤
        Real.sin (π * c / 2) -
          ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c t := by
    intro N hN
    have h1 := dual_upper_bound_finite hc0 hc1 hN (fun k _ => hφ_ac k) (fun k _ => hφ_ac_neg k) hspeed
    have h2 := dual_identity_phiStar hc0 hc1 hN
    linarith
  -- As N → ∞, ∫_{-Nπ}^{Nπ} nu c t * φ t dt → ∫ t, nu c t * φ t = 0
  have hint_prod : Integrable (fun t => nu c t * φ t) volume := by
    refine (integrable_nu hc0 hc1).norm.mono'
      ((continuous_nu hc0 hc1).mul hlip.continuous).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |nu c t| * |φ t| ≤ |nu c t| * 1 := mul_le_mul_of_nonneg_left (hbdd t) (abs_nonneg _)
      _ = |nu c t| := mul_one _
  have htend_φ : Tendsto (fun N : ℕ => ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * φ t)
      atTop (𝓝 0) := by
    rw [← horth]
    have hbot : Tendsto (fun N : ℕ => -((N : ℝ) * π)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
    have htop : Tendsto (fun N : ℕ => (N : ℝ) * π) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos
    exact intervalIntegral_tendsto_integral hint_prod hbot htop
  have htend_star := tendsto_integral_nu_phiStar_zero hc0 hc1
  have hlhs_tend : Tendsto (fun N : ℕ => φ 0 - ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * φ t)
      atTop (𝓝 (φ 0)) := by
    simpa using tendsto_const_nhds.sub htend_φ
  have hrhs_tend : Tendsto (fun N : ℕ => Real.sin (π * c / 2) -
      ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c t)
      atTop (𝓝 (Real.sin (π * c / 2))) := by
    simpa using tendsto_const_nhds.sub htend_star
  exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.eventually_atTop.mpr ⟨1, hN_le⟩)

/-- **Theorem 1 (Full Translation-Invariant Sharp Nonlinear Bohr–Favard Inequality)**:
Under the same hypotheses (with orthogonality of all translates `t ↦ φ(t + t₀)` to `nu c`),
`|φ t₀| ≤ sin(π c / 2)` for every `t₀ : ℝ`. -/
theorem nonlinear_bohr_favard {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ : ℝ → ℝ} {K : NNReal} (hlip : LipschitzWith K φ)
    (hbdd : ∀ t : ℝ, |φ t| ≤ 1)
    (hspeed : ∀ᵐ t ∂volume, φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1)
    (horth : ∀ t₀ : ℝ, ∫ t : ℝ, nu c t * φ (t + t₀) = 0) (t₀ : ℝ) :
    |φ t₀| ≤ Real.sin (π * c / 2) := by
  rw [abs_le]
  have hshift_lip : LipschitzWith K (fun t => φ (t + t₀)) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ => by
      simpa [Real.dist_eq] using hlip.dist_le_mul (t₁ + t₀) (t₂ + t₀)
  have hshift_speed : ∀ᵐ t ∂volume, (fun s => φ (s + t₀)) t ^ 2 + (deriv (fun s => φ (s + t₀)) t / c) ^ 2 ≤ 1 := by
    have hmp := (MeasureTheory.measurePreserving_add_right volume t₀).quasiMeasurePreserving.ae hspeed
    filter_upwards [hmp] with t ht
    have hd : deriv (fun s => φ (s + t₀)) t = deriv φ (t + t₀) := deriv_comp_add_const φ t₀ t
    rw [hd]; exact ht
  constructor
  · have hneg_lip : LipschitzWith K (fun t => -φ (t + t₀)) :=
      LipschitzWith.of_dist_le_mul fun t₁ t₂ => by
        simpa [Real.dist_eq, abs_sub_comm] using hshift_lip.dist_le_mul t₁ t₂
    have hneg_speed : ∀ᵐ t ∂volume,
        (fun s => -φ (s + t₀)) t ^ 2 + (deriv (fun s => -φ (s + t₀)) t / c) ^ 2 ≤ 1 := by
      filter_upwards [hshift_speed] with t ht
      have hd : deriv (fun s => -φ (s + t₀)) t = -deriv (fun s => φ (s + t₀)) t := deriv.neg
      rw [hd, neg_sq, neg_div, neg_sq]; exact ht
    have hneg_orth : ∫ t : ℝ, nu c t * (-φ (t + t₀)) = 0 := by
      simp_rw [mul_neg]; rw [integral_neg, horth t₀, neg_zero]
    have h := nonlinear_bohr_favard_zero hc0 hc1 hneg_lip (fun t => by rw [abs_neg]; exact hbdd _)
      hneg_speed hneg_orth
    simp only [zero_add] at h
    linarith
  · have h := nonlinear_bohr_favard_zero hc0 hc1 hshift_lip (fun t => hbdd _) hshift_speed (horth t₀)
    simpa using h

/-- **Exact Sharpness of Theorem 1 (Full Admissibility + Attainment)**:
For every `c ∈ (0, 1)`, the sine-triangle wave `phiStar c` attains `phiStar c 0 = sin(π c / 2)`
while satisfying **every** hypothesis of `nonlinear_bohr_favard`: global `c`-Lipschitzness,
`|phiStar c t| ≤ 1`, exact spherical speed equality `φ(t)^2 + (φ'(t)/c)^2 = 1` a.e., and
orthogonality `∫ nu c t * phiStar c (t + t₀) dt = 0` for all shifts `t₀ : ℝ`. -/
theorem nonlinear_bohr_favard_sharp {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    phiStar c 0 = Real.sin (π * c / 2) ∧
    LipschitzWith (Real.toNNReal c) (phiStar c) ∧
    (∀ t : ℝ, |phiStar c t| ≤ 1) ∧
    (∀ᵐ t ∂volume, phiStar c t ^ 2 + (deriv (phiStar c) t / c) ^ 2 = 1) ∧
    (∀ t₀ : ℝ, ∫ t : ℝ, nu c t * phiStar c (t + t₀) = 0) := by
  refine ⟨phiStar_zero c, lipschitzWith_phiStar (le_of_lt hc0), abs_phiStar_le_one c,
    phiStar_speed_ae hc0, fun t₀ => ?_⟩
  have hcont : Continuous (fun t : ℝ => phiStar c (t + t₀)) :=
    (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_cos))).comp
      (continuous_id.add continuous_const)
  have hint : Integrable (fun t => nu c t * phiStar c (t + t₀)) volume := by
    refine (integrable_nu hc0 hc1).norm.mono' ((continuous_nu hc0 hc1).mul hcont).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    calc |nu c t| * |phiStar c (t + t₀)| ≤ |nu c t| * 1 :=
          mul_le_mul_of_nonneg_left (abs_phiStar_le_one c (t + t₀)) (abs_nonneg _)
      _ = |nu c t| := mul_one _
  have h1 : Tendsto (fun N : ℕ => ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), nu c t * phiStar c (t + t₀))
      atTop (𝓝 (∫ t : ℝ, nu c t * phiStar c (t + t₀))) :=
    intervalIntegral_tendsto_integral hint
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos))
      (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  exact tendsto_nhds_unique h1 (tendsto_integral_nu_phiStar_shift_zero hc0 hc1 t₀)

end NonlinearBohrFavard

end
