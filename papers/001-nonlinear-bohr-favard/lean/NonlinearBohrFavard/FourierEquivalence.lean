module

public import NonlinearBohrFavard.Theorem1
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-!
# Distributional Fourier Support Implication, Arcsine Speed Equivalence, and Extremizer Support

This module formalizes the remaining analytic links stated in Theorem 1.1 and Remark 2.6:

1. `spherical_speed_iff_arcsin_lipschitz`: for `c > 0` and `φ : ℝ → ℝ` with `|φ t| ≤ 1`,
   `φ` is globally Lipschitz with spherical speed bound `φ(t)^2 + (deriv φ t / c)^2 ≤ 1` a.e.
   **if and only if** `Real.arcsin ∘ φ` is globally `c`-Lipschitz.
2. `integral_nu_shift_eq_zero_of_fourier_support` (Remark 2.6): for any bounded measurable
   `φ : ℝ → ℝ` with distributional Fourier support in `(-∞, -1] ∪ [1, ∞)` (i.e. orthogonal
   to inverse Fourier transforms of all `C_c^∞(-1, 1)` test functions), every translate obeys
   `∫ t, nu c t * φ (t + t₀) = 0`.
3. `nonlinear_bohr_favard_fourier`: **Theorem 1.1** stated directly from distributional
   high-pass Fourier support `HasHighPassFourierSupport φ` and the arcsine Lipschitz condition.
4. `phiStar_fourier_support`: the extremal sine-triangle wave `phiStar c` satisfies
   `HasHighPassFourierSupport (phiStar c)`.
-/

noncomputable section

open Complex Real MeasureTheory Set Filter Topology
open scoped Real

namespace NonlinearBohrFavard

/-! ### Part 1: Equivalence of the Spherical Speed Bound and `c`-Lipschitzness of `arcsin ∘ φ` -/

private lemma ae_differentiableAt_of_lipschitzWith {K : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) :
    ∀ᵐ t ∂volume, DifferentiableAt ℝ f t := by
  have hall : ∀ᵐ t ∂volume, ∀ n : ℤ,
      t ∈ uIcc (n : ℝ) ((n + 1 : ℤ) : ℝ) → DifferentiableAt ℝ f t :=
    ae_all_iff.mpr fun n =>
      ((hf.lipschitzOnWith).absolutelyContinuousOnInterval (a := (n : ℝ))
        (b := ((n + 1 : ℤ) : ℝ))).ae_differentiableAt
  filter_upwards [hall] with t ht
  refine ht ⌊t⌋ ?_
  rw [uIcc_of_le (by push_cast; linarith)]
  exact ⟨Int.floor_le t, by push_cast; exact le_of_lt (Int.lt_floor_add_one t)⟩

private lemma ae_abs_deriv_le_of_lipschitzWith {K : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) :
    ∀ᵐ t ∂volume, |deriv f t| ≤ (K : ℝ) := by
  filter_upwards with t
  have hnorm : ‖deriv f t‖ ≤ (K : ℝ) := norm_deriv_le_of_lipschitz hf
  simpa [Real.norm_eq_abs] using hnorm

/-- **Arcsine Speed Equivalence (Theorem 1.1)**:
For `c > 0` and `φ : ℝ → ℝ` with `∀ t, |φ t| ≤ 1`, `φ` is globally Lipschitz with
`φ(t)^2 + (deriv φ t / c)^2 ≤ 1` a.e. if and only if `Real.arcsin ∘ φ` is globally `c`-Lipschitz. -/
theorem spherical_speed_iff_arcsin_lipschitz {c : ℝ} (hc0 : 0 < c) {φ : ℝ → ℝ}
    (hbdd : ∀ t : ℝ, |φ t| ≤ 1) :
    ((∃ K : NNReal, LipschitzWith K φ) ∧
      ∀ᵐ t ∂volume, φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1) ↔
    LipschitzWith (Real.toNNReal c) (Real.arcsin ∘ φ) := by
  constructor
  · rintro ⟨⟨K, hlip⟩, hspeed⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [Real.coe_toNNReal c (le_of_lt hc0), Real.dist_eq, Real.dist_eq]
    have hscaled : ∀ ε : ℝ, 0 < ε → ε < 1 →
        |Real.arcsin ((1 - ε) * φ x) - Real.arcsin ((1 - ε) * φ y)| ≤ c * |x - y| := by
      intro ε hε0 hε1
      set ψ : ℝ → ℝ := fun t => (1 - ε) * φ t
      set θ : ℝ → ℝ := fun t => Real.arcsin (ψ t)
      have h1ε_pos : 0 < 1 - ε := by linarith
      have hψ_bdd : ∀ t, |ψ t| ≤ 1 - ε := fun t => by
        dsimp only [ψ]; rw [abs_mul, abs_of_pos h1ε_pos]
        calc (1 - ε) * |φ t| ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left (hbdd t) (le_of_lt h1ε_pos)
          _ = 1 - ε := mul_one _
      have hψ_lip : LipschitzWith (Real.toNNReal (1 - ε) * K) ψ := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b
        simp only [ψ, Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (le_of_lt h1ε_pos)]
        rw [← mul_sub, abs_mul, abs_of_pos h1ε_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hlip.dist_le_mul a b) (le_of_lt h1ε_pos)
      have hrad_pos : ∀ z : ℝ, |z| ≤ 1 - ε → 0 < Real.sqrt (1 - z ^ 2) := fun z hz => by
        apply Real.sqrt_pos.mpr
        have hsq : z ^ 2 ≤ (1 - ε) ^ 2 := by nlinarith [abs_le.mp hz]
        nlinarith
      have hM_bound : ∀ z : ℝ, |z| ≤ 1 - ε → 1 / Real.sqrt (1 - z ^ 2) ≤ 1 / Real.sqrt (1 - (1 - ε) ^ 2) := by
        intro z hz
        have h1 : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
        have h2 : 1 - (1 - ε) ^ 2 ≤ 1 - z ^ 2 := by nlinarith [abs_le.mp hz]
        exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr h1) (Real.sqrt_le_sqrt h2)
      set L_arc : ℝ := 1 / Real.sqrt (1 - (1 - ε) ^ 2)
      have hL_pos : 0 < L_arc := div_pos zero_lt_one (Real.sqrt_pos.mpr (by nlinarith))
      have harcsin_lip : ∀ u v : ℝ, |u| ≤ 1 - ε → |v| ≤ 1 - ε →
          |Real.arcsin u - Real.arcsin v| ≤ L_arc * |u - v| := by
        intro u v hu hv
        wlog huv : u ≤ v generalizing u v
        · rw [abs_sub_comm (Real.arcsin u), abs_sub_comm u]
          exact this v u hv hu (le_of_not_ge huv)
        have hderiv : ∀ z ∈ Icc u v, HasDerivAt Real.arcsin (1 / Real.sqrt (1 - z ^ 2)) z := by
          intro z hz
          have hz_abs : |z| ≤ 1 - ε := abs_le.mpr
            ⟨le_trans (abs_le.mp hu).1 hz.1, le_trans hz.2 (abs_le.mp hv).2⟩
          exact Real.hasDerivAt_arcsin (by linarith [abs_le.mp hz_abs]) (by linarith [abs_le.mp hz_abs])
        have hcont : ContinuousOn (fun z => 1 / Real.sqrt (1 - z ^ 2)) (Icc u v) := by
          intro z hz
          have hz_abs : |z| ≤ 1 - ε := abs_le.mpr
            ⟨le_trans (abs_le.mp hu).1 hz.1, le_trans hz.2 (abs_le.mp hv).2⟩
          exact ((continuousAt_const.div
            (Real.continuous_sqrt.continuousAt.comp
              (continuousAt_const.sub (continuousAt_id.pow 2)))
            (ne_of_gt (hrad_pos z hz_abs)))).continuousWithinAt
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun z hz => hderiv z (by rwa [uIcc_of_le huv] at hz))
          (hcont.mono (by rw [uIcc_of_le huv])).intervalIntegrable
        rw [abs_sub_comm, ← hftc]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := L_arc)
          (a := u) (b := v) (f := fun z => 1 / Real.sqrt (1 - z ^ 2)) fun z hz => by
          rw [uIoc_of_le huv] at hz
          have hz_abs : |z| ≤ 1 - ε := abs_le.mpr
            ⟨le_trans (abs_le.mp hu).1 (le_of_lt hz.1), le_trans hz.2 (abs_le.mp hv).2⟩
          rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (hrad_pos z hz_abs))]
          exact hM_bound z hz_abs
        rw [Real.norm_eq_abs, abs_sub_comm v u] at hle
        exact hle
      have hθ_lip : LipschitzWith (Real.toNNReal L_arc * (Real.toNNReal (1 - ε) * K)) θ := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro a b
        simp only [θ, Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (le_of_lt hL_pos),
          Real.coe_toNNReal _ (le_of_lt h1ε_pos)]
        have h2 := hψ_lip.dist_le_mul a b
        simp only [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (le_of_lt h1ε_pos)] at h2
        calc |Real.arcsin (ψ a) - Real.arcsin (ψ b)|
            ≤ L_arc * |ψ a - ψ b| := harcsin_lip _ _ (hψ_bdd a) (hψ_bdd b)
          _ ≤ L_arc * ((1 - ε) * (K : ℝ) * |a - b|) := mul_le_mul_of_nonneg_left h2 (le_of_lt hL_pos)
          _ = L_arc * ((1 - ε) * (K : ℝ)) * |a - b| := by ring
      have hθ_deriv_ae : ∀ᵐ t ∂volume, |deriv θ t| ≤ c := by
        filter_upwards [ae_differentiableAt_of_lipschitzWith hlip, hspeed] with t hdiff ht
        have hψ_d : HasDerivAt ψ ((1 - ε) * deriv φ t) t :=
          (hdiff.hasDerivAt).const_mul (1 - ε)
        have hψ_ne : ψ t ≠ -1 ∧ ψ t ≠ 1 := by
          have := abs_le.mp (hψ_bdd t); constructor <;> linarith
        have hθ_d : HasDerivAt θ ((1 / Real.sqrt (1 - ψ t ^ 2)) * ((1 - ε) * deriv φ t)) t :=
          (Real.hasDerivAt_arcsin hψ_ne.1 hψ_ne.2).comp t hψ_d
        rw [hθ_d.deriv, abs_mul, abs_mul, abs_of_pos h1ε_pos,
          abs_of_pos (div_pos zero_lt_one (hrad_pos (ψ t) (hψ_bdd t)))]
        have hsq_rad : (deriv φ t / c) ^ 2 ≤ 1 - ψ t ^ 2 := by
          have h1 : ψ t ^ 2 ≤ φ t ^ 2 := by
            dsimp only [ψ]; rw [mul_pow]
            have : (1 - ε) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg (φ t)]
          linarith
        have habs_d : |deriv φ t| / c ≤ Real.sqrt (1 - ψ t ^ 2) := by
          have h := Real.sqrt_le_sqrt hsq_rad
          rwa [Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hc0] at h
        have hrad_p := hrad_pos (ψ t) (hψ_bdd t)
        have h1 : (1 / Real.sqrt (1 - ψ t ^ 2)) * ((1 - ε) * |deriv φ t|) ≤ (1 - ε) * c := by
          have hd_le : |deriv φ t| ≤ c * Real.sqrt (1 - ψ t ^ 2) := by
            rwa [div_le_iff₀ hc0, mul_comm] at habs_d
          rw [one_div, inv_mul_le_iff₀ hrad_p]
          nlinarith
        nlinarith
      -- Bound |θ x - θ y| ≤ c * |x - y| by ordering endpoints and applying FTC for AC functions
      have hpair : ∀ a b : ℝ, a ≤ b → |θ b - θ a| ≤ c * (b - a) := by
        intro a b hab
        have hac : AbsolutelyContinuousOnInterval θ a b :=
          (hθ_lip.lipschitzOnWith).absolutelyContinuousOnInterval
        rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab]
        calc |∫ t in Ioc a b, deriv θ t|
            ≤ ∫ t in Ioc a b, |deriv θ t| := abs_integral_le_integral_abs
          _ ≤ ∫ _ in Ioc a b, c := by
              apply MeasureTheory.integral_mono_ae
              · exact (hac.intervalIntegrable_deriv.1).abs
              · exact integrableOn_const
              · filter_upwards [ae_restrict_of_ae hθ_deriv_ae] with t ht using ht
          _ = c * (b - a) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]
      change |θ x - θ y| ≤ c * |x - y|
      rcases le_total y x with hyx | hxy
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact hpair y x hyx
      · rw [abs_sub_comm (θ x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hpair x y hxy
    have hinv0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcoeff : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv0
    have htend_x : Tendsto (fun n : ℕ => Real.arcsin ((1 - 1 / ((n : ℝ) + 2)) * φ x))
        atTop (𝓝 (Real.arcsin (φ x))) :=
      Real.continuous_arcsin.continuousAt.tendsto.comp
        (by simpa using hcoeff.mul (tendsto_const_nhds (x := φ x)))
    have htend_y : Tendsto (fun n : ℕ => Real.arcsin ((1 - 1 / ((n : ℝ) + 2)) * φ y))
        atTop (𝓝 (Real.arcsin (φ y))) :=
      Real.continuous_arcsin.continuousAt.tendsto.comp
        (by simpa using hcoeff.mul (tendsto_const_nhds (x := φ y)))
    have htend : Tendsto (fun n : ℕ =>
        |Real.arcsin ((1 - 1 / ((n : ℝ) + 2)) * φ x) - Real.arcsin ((1 - 1 / ((n : ℝ) + 2)) * φ y)|)
        atTop (𝓝 |Real.arcsin (φ x) - Real.arcsin (φ y)|) :=
      (htend_x.sub htend_y).abs
    exact le_of_tendsto htend (Eventually.of_forall fun n =>
      hscaled (1 / ((n : ℝ) + 2)) (by positivity)
        (by rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith))
  · intro hlip_arc
    refine ⟨⟨Real.toNNReal c, ?_⟩, ?_⟩
    · have hsin : LipschitzWith 1 Real.sin := Real.lipschitzWith_sin
      have hcomp := hsin.comp hlip_arc
      have heq : Real.sin ∘ (Real.arcsin ∘ φ) = φ := by
        ext t; exact Real.sin_arcsin (abs_le.mp (hbdd t)).1 (abs_le.mp (hbdd t)).2
      rw [heq, one_mul] at hcomp
      exact hcomp
    · filter_upwards [ae_differentiableAt_of_lipschitzWith hlip_arc,
          ae_abs_deriv_le_of_lipschitzWith hlip_arc] with t hdiff hderiv_le
      have hφ_d : HasDerivAt φ (Real.cos (Real.arcsin (φ t)) * deriv (Real.arcsin ∘ φ) t) t := by
        have hcomp_d : HasDerivAt (fun s => Real.sin ((Real.arcsin ∘ φ) s))
            (Real.cos (Real.arcsin (φ t)) * deriv (Real.arcsin ∘ φ) t) t :=
          (Real.hasDerivAt_sin _).comp t hdiff.hasDerivAt
        exact hcomp_d.congr_of_eventuallyEq (Eventually.of_forall fun s =>
          (Real.sin_arcsin (abs_le.mp (hbdd s)).1 (abs_le.mp (hbdd s)).2).symm)
      rw [hφ_d.deriv]
      have hcos_sq : Real.cos (Real.arcsin (φ t)) ^ 2 = 1 - φ t ^ 2 := by
        rw [Real.cos_arcsin, Real.sq_sqrt (by nlinarith [abs_le.mp (hbdd t)])]
      have hder_c : |deriv (Real.arcsin ∘ φ) t| ≤ c := by
        rwa [Real.coe_toNNReal c (le_of_lt hc0)] at hderiv_le
      have hder_sq : (deriv (Real.arcsin ∘ φ) t / c) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos hc0)]
        nlinarith [abs_le.mp hder_c]
      have hmul : (Real.cos (Real.arcsin (φ t)) * deriv (Real.arcsin ∘ φ) t / c) ^ 2 =
          Real.cos (Real.arcsin (φ t)) ^ 2 * (deriv (Real.arcsin ∘ φ) t / c) ^ 2 := by ring
      rw [hmul, hcos_sq]
      nlinarith [sq_nonneg (φ t), abs_le.mp (hbdd t)]

/-! ### Part 2: Distributional High-Pass Fourier Support (Remark 2.6) -/

/-- Inverse Fourier transform `η̌(t) = (2π)⁻¹ ∫ η(ξ) e^{i t ξ} dξ` of a test function `η : ℝ → ℂ`. -/
def invFourier (η : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ ξ : ℝ, η ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ))

/-- Distributional high-pass Fourier support `supp(φ̂) ⊂ (-∞, -1] ∪ [1, ∞)`:
pairing `φ` against the inverse Fourier transform of every `C_c^∞(-1, 1)` test function
vanishes identically. -/
def HasHighPassFourierSupport (φ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) η → tsupport η ⊆ Ioo (-1 : ℝ) 1 →
    ∫ t : ℝ, invFourier η t * (φ t : ℂ) = 0

private lemma contDiff_deriv_top {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have h : ContDiff ℝ ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) f := by simpa using hf
  exact (contDiff_succ_iff_deriv.mp h).2.2

private lemma deriv_zero_outside_tsupport {η : ℝ → ℂ} {x : ℝ} (hx : x ∉ tsupport η) :
    η x = 0 ∧ deriv η x = 0 := by
  have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
  have hev : η =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  refine ⟨h0, ?_⟩
  rw [hev.deriv_eq]
  simp

private lemma invFourier_eq_intervalIntegral {η : ℝ → ℂ} (hsupp : tsupport η ⊆ Ioo (-1 : ℝ) 1)
    (t : ℝ) :
    invFourier η t = (2 * π : ℂ)⁻¹ * ∫ ξ in (-1 : ℝ)..1, η ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ)) := by
  unfold invFourier
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ => ?_
  have hnot : ξ ∉ tsupport η := fun h => hξ (Ioo_subset_Ioc_self (hsupp h))
  rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

private lemma continuous_invFourier {η : ℝ → ℂ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsupp : tsupport η ⊆ Ioo (-1 : ℝ) 1) :
    Continuous (invFourier η) := by
  have heq : invFourier η = fun t : ℝ =>
      (2 * π : ℂ)⁻¹ * ∫ ξ in (-1 : ℝ)..1, η ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ)) :=
    funext (invFourier_eq_intervalIntegral hsupp)
  rw [heq]
  have hcont2 : Continuous (fun p : ℝ × ℝ => η p.2 * Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ))) :=
    (hη.continuous.comp continuous_snd).mul
      (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd)))
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 (-1) 1)

/-- Any `η ∈ C_c^∞(-1, 1)` has `invFourier η ∈ L¹(ℝ)` (by two integrations by parts on `[-1, 1]`). -/
lemma integrable_invFourier {η : ℝ → ℂ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hsupp : tsupport η ⊆ Ioo (-1 : ℝ) 1) :
    Integrable (invFourier η) volume := by
  have hη1 : ContDiff ℝ (⊤ : ℕ∞) (deriv η) := contDiff_deriv_top hη
  have hη2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv η)) := contDiff_deriv_top hη1
  have hsupp1 : tsupport (deriv η) ⊆ Ioo (-1 : ℝ) 1 :=
    (tsupport_deriv_subset (f := η)).trans hsupp
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη2.continuous.continuousOn (s := Icc (-1 : ℝ) 1))
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨by norm_num, by norm_num⟩)
  have hdecay : ∀ t : ℝ, t ≠ 0 → ‖invFourier η t‖ ≤ M / (π * t ^ 2) := by
    intro t ht
    rw [invFourier_eq_intervalIntegral hsupp t]
    have hit_ne : I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)
    have hibp : ∀ (f : ℝ → ℂ), ContDiff ℝ (⊤ : ℕ∞) f → tsupport f ⊆ Ioo (-1 : ℝ) 1 →
        ∫ ξ in (-1 : ℝ)..1, f ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ)) =
        -(I * (t : ℂ))⁻¹ * ∫ ξ in (-1 : ℝ)..1, deriv f ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ)) := by
      intro f hf hfsupp
      have hu : ∀ ξ ∈ uIcc (-1 : ℝ) 1, HasDerivAt f (deriv f ξ) ξ := fun ξ _ =>
        (hf.differentiable (by simp) ξ).hasDerivAt
      have hv : ∀ ξ ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (I * (t : ℂ))⁻¹ * Complex.exp (I * (t : ℂ) * (s : ℂ)))
            (Complex.exp (I * (t : ℂ) * (ξ : ℂ))) ξ := by
        intro ξ _
        have hlin : HasDerivAt (fun w : ℂ => I * (t : ℂ) * w) (I * (t : ℂ)) (ξ : ℂ) := by
          simpa using (hasDerivAt_id (ξ : ℂ)).const_mul (I * (t : ℂ))
        have hexp := ((Complex.hasDerivAt_exp _).comp (ξ : ℂ) hlin).const_mul (I * (t : ℂ))⁻¹
        exact hexp.comp_ofReal.congr_deriv (by field_simp [hit_ne])
      have hu' : IntervalIntegrable (deriv f) volume (-1) 1 :=
        (contDiff_deriv_top hf).continuous.intervalIntegrable _ _
      have hv' : IntervalIntegrable (fun ξ : ℝ => Complex.exp (I * (t : ℂ) * (ξ : ℂ))) volume (-1) 1 :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
      have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
      have hf1 : f 1 = 0 := (deriv_zero_outside_tsupport (fun h => by linarith [(hfsupp h).2])).1
      have hfm1 : f (-1) = 0 := (deriv_zero_outside_tsupport (fun h => by linarith [(hfsupp h).1])).1
      rw [h, hf1, hfm1]
      simp only [zero_mul, sub_self, zero_sub]
      have hpull : ∫ ξ in (-1 : ℝ)..1, deriv f ξ * ((I * (t : ℂ))⁻¹ * Complex.exp (I * (t : ℂ) * (ξ : ℂ))) =
          (I * (t : ℂ))⁻¹ * ∫ ξ in (-1 : ℝ)..1, deriv f ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ)) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext ξ; ring
      rw [hpull]; ring
    rw [hibp η hη hsupp, hibp (deriv η) hη1 hsupp1]
    have hnorm_int : ‖∫ ξ in (-1 : ℝ)..1, deriv (deriv η) ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ))‖ ≤ 2 * M := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := (-1 : ℝ)) (b := 1)
        (f := fun ξ => deriv (deriv η) ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ))) fun ξ hξ => by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
        rw [norm_mul, Complex.norm_exp]
        have hre : (I * (t : ℂ) * (ξ : ℂ)).re = 0 := by simp
        rw [hre, Real.exp_zero, mul_one]
        exact hM ξ ⟨le_of_lt hξ.1, hξ.2⟩
      have hlen : |(1 : ℝ) - (-1)| = 2 := by norm_num
      rw [hlen] at hb; linarith
    have hnorm_it : ‖(I * (t : ℂ))⁻¹‖ = |t|⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hnorm_2pi : ‖(2 * π : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    simp only [norm_mul, norm_neg, hnorm_2pi, hnorm_it]
    calc (2 * π)⁻¹ * (|t|⁻¹ * (|t|⁻¹ * ‖∫ ξ in (-1 : ℝ)..1,
            deriv (deriv η) ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ))‖))
        ≤ (2 * π)⁻¹ * (|t|⁻¹ * (|t|⁻¹ * (2 * M))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = M / (π * t ^ 2) := by
          have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
          field_simp [Real.pi_ne_zero, ht]
          nlinarith [ht2]
  have hint_pos : IntegrableOn (invFourier η) (Ioi 1) volume := by
    refine (integrableOn_inv_sq_Ioi.const_mul (M / π)).mono'
      (continuous_invFourier hη hsupp).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : t ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
    calc ‖invFourier η t‖ ≤ M / (π * t ^ 2) := hdecay t ht0
      _ = M / π * (1 / t ^ 2) := by ring
  have hint_mid : IntegrableOn (invFourier η) (Icc (-1) 1) volume :=
    (continuous_invFourier hη hsupp).continuousOn.integrableOn_Icc
  have hint_neg : IntegrableOn (invFourier η) (Iio (-1)) volume := by
    have hinv_neg : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Iio (-1)) volume := by
      have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 1) (f := fun t : ℝ => 1 / t ^ 2)
      have hpre : (Neg.neg ⁻¹' Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by ext t; simp [lt_neg]
      rw [hpre] at hcomp
      exact (hcomp.mpr integrableOn_inv_sq_Ioi).congr_fun (fun t _ => by simp) measurableSet_Iio
    refine (hinv_neg.const_mul (M / π)).mono'
      (continuous_invFourier hη hsupp).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have ht0 : t ≠ 0 := ne_of_lt (lt_trans ht (by norm_num : (-1 : ℝ) < 0))
    calc ‖invFourier η t‖ ≤ M / (π * t ^ 2) := hdecay t ht0
      _ = M / π * (1 / t ^ 2) := by ring
  have hunion : (Iio (-1 : ℝ) ∪ Icc (-1 : ℝ) 1) ∪ Ioi (1 : ℝ) = univ := by
    ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · left; left; exact h1
    · rcases le_or_gt t 1 with h2 | h2
      · left; right; exact ⟨h1, h2⟩
      · right; exact h2
  rw [← integrableOn_univ, ← hunion]
  exact (hint_neg.union hint_mid).union hint_pos

/-- **Remark 2.6 (Distributional Fourier-Support Implication)**:
For any `c ∈ (0, 1)` and any bounded measurable function `φ : ℝ → ℝ` with
`HasHighPassFourierSupport φ` (i.e. `supp(φ̂) ⊂ (-∞, -1] ∪ [1, ∞)` distributionally),
every translate `t ↦ φ(t + t₀)` is orthogonal to the dual kernel `nu c`:
`∫ t, nu c t * φ (t + t₀) = 0`. -/
theorem integral_nu_shift_eq_zero_of_fourier_support {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ : ℝ → ℝ} (hmeas : AEStronglyMeasurable φ volume) {B : ℝ} (hB : ∀ t : ℝ, |φ t| ≤ B)
    (hsupp : HasHighPassFourierSupport φ) (t₀ : ℝ) :
    ∫ t : ℝ, nu c t * φ (t + t₀) = 0 := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hZ_pos : 0 < ∫ u : ℝ, b u := b.integral_pos
  set Z : ℝ := ∫ u : ℝ, b u
  let ρ : ℝ → ℝ := fun u => b u / Z
  have hρ_smooth : ContDiff ℝ (⊤ : ℕ∞) ρ := (b.contDiff (n := (⊤ : ℕ∞))).div_const Z
  have hρ_nn : ∀ u, 0 ≤ ρ u := fun u => div_nonneg b.nonneg (le_of_lt hZ_pos)
  have hρ_supp : Function.support ρ = Ioo (-1 : ℝ) 1 := by
    ext u
    simp only [Function.mem_support, ρ, div_ne_zero_iff, mem_Ioo]
    rw [and_iff_left (ne_of_gt hZ_pos)]
    have h1 : b u ≠ 0 ↔ u ∈ Metric.ball (0 : ℝ) 1 := by
      have h := Set.ext_iff.mp b.support_eq u
      simpa only [Function.mem_support] using h
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using h1
  have hρ_int : Integrable ρ volume := b.integrable.div_const Z
  have hρ_integral : ∫ u : ℝ, ρ u = 1 := by
    dsimp only [ρ]; rw [integral_div, div_self (ne_of_gt hZ_pos)]
  let checkRho : ℝ → ℂ := fun s => ∫ u : ℝ, (ρ u : ℂ) * Complex.exp (I * (s : ℂ) * (u : ℂ))
  have hcheckRho_bound : ∀ s : ℝ, ‖checkRho s‖ ≤ 1 := fun s => by
    dsimp only [checkRho]
    calc ‖∫ u : ℝ, (ρ u : ℂ) * Complex.exp (I * (s : ℂ) * (u : ℂ))‖
        ≤ ∫ u : ℝ, ‖(ρ u : ℂ) * Complex.exp (I * (s : ℂ) * (u : ℂ))‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, ρ u := by
          congr 1; ext u
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ_nn u), Complex.norm_exp]
          have hre : (I * (s : ℂ) * (u : ℂ)).re = 0 := by simp
          rw [hre, Real.exp_zero, mul_one]
      _ = 1 := hρ_integral
  have hcheckRho_tendsto : ∀ t : ℝ,
      Tendsto (fun n : ℕ => checkRho ((1 / ((n : ℝ) + 2)) * t)) atTop (𝓝 1) := by
    intro t
    have h1 : (1 : ℂ) = ∫ u : ℝ, (ρ u : ℂ) := by
      have hc := Complex.ofRealCLM.integral_comp_comm hρ_int
      simpa [hρ_integral] using hc.symm
    rw [h1]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence ρ ?_ hρ_int ?_ ?_
    · intro n
      exact ((Complex.continuous_ofReal.comp hρ_smooth.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · intro n
      filter_upwards with u
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ_nn u), Complex.norm_exp]
      have hre : (I * (((1 / ((n : ℝ) + 2)) * t : ℝ) : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
    · filter_upwards with u
      have harg : Tendsto (fun n : ℕ => I * (((1 / ((n : ℝ) + 2)) * t : ℝ) : ℂ) * (u : ℂ))
          atTop (𝓝 0) := by
        have hreal : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 2)) * t) atTop (𝓝 0) := by
          have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using hinv.mul (tendsto_const_nhds (x := t))
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
        simpa using ((tendsto_const_nhds (x := I)).mul hc).mul (tendsto_const_nhds (x := (u : ℂ)))
      simpa using (tendsto_const_nhds (x := (ρ u : ℂ))).mul
        (Complex.continuous_exp.continuousAt.tendsto.comp harg)
  -- Step 1: For every r ∈ (0, 1), prove ∫ r * nu c (r * t) * φ (t + t₀) = 0
  have hdil_zero : ∀ r : ℝ, 0 < r → r < 1 →
      ∫ t : ℝ, (r * nu c (r * t)) * φ (t + t₀) = 0 := by
    intro r hr0 hr1
    let G : ℝ → ℂ := fun v => if |v| ≤ r then F c ((v / r : ℝ) : ℂ) else 0
    have hF_c : ContinuousOn (fun x : ℝ => F c (x : ℂ)) (Icc (-1 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_F_real hc0 hc1)).congr
        fun x _ => F_ofReal_eq_re c x
    have hG_int : Integrable G volume := by
      have hcont : ContinuousOn (fun v : ℝ => F c ((v / r : ℝ) : ℂ)) (Icc (-r) r) := by
        refine hF_c.comp (continuous_id.div_const r).continuousOn fun v hv => ?_
        exact ⟨by rw [le_div_iff₀ hr0]; linarith [hv.1], by rw [div_le_iff₀ hr0]; linarith [hv.2]⟩
      have hion : IntegrableOn (fun v : ℝ => F c ((v / r : ℝ) : ℂ)) (Icc (-r) r) volume :=
        hcont.integrableOn_Icc
      have heq : G = Set.indicator (Icc (-r) r) (fun v : ℝ => F c ((v / r : ℝ) : ℂ)) := by
        ext v; simp only [G, Set.indicator, mem_Icc, abs_le]
      rw [heq]
      exact (integrable_indicator_iff measurableSet_Icc).mpr hion
    have hmoll_zero : ∀ ε : ℝ, 0 < ε → ε < (1 - r) / 2 →
        ∫ t : ℝ, ((r * nu c (r * t) : ℝ) : ℂ) * checkRho (ε * t) * (φ (t + t₀) : ℂ) = 0 := by
      intro ε hε0 hε1
      let ρε : ℝ → ℂ := fun u => ((ε⁻¹ * ρ (u / ε) : ℝ) : ℂ)
      have hρε_smooth : ContDiff ℝ (⊤ : ℕ∞) ρε :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hρ_smooth.comp (contDiff_id.div_const ε)))
      have hρε_supp : tsupport ρε ⊆ Icc (-ε) ε := by
        refine closure_minimal ?_ isClosed_Icc
        intro u hu
        have hne : ε⁻¹ * ρ (u / ε) ≠ 0 := by
          intro h0; apply hu; dsimp only [ρε]; rw [h0, Complex.ofReal_zero]
        have hρ_ne : ρ (u / ε) ≠ 0 := right_ne_zero_of_mul hne
        have hmem : u / ε ∈ Ioo (-1 : ℝ) 1 := by
          rw [← hρ_supp, Function.mem_support]; exact hρ_ne
        have hlo : (-1 : ℝ) * ε < u := (lt_div_iff₀ hε0).mp hmem.1
        have hhi : u < 1 * ε := (div_lt_iff₀ hε0).mp hmem.2
        exact ⟨by linarith, by linarith⟩
      have hρε_cs : HasCompactSupport ρε := HasCompactSupport.of_support_subset_isCompact
        isCompact_Icc (subset_closure.trans hρε_supp)
      let η0 : ℝ → ℂ := MeasureTheory.convolution G ρε (ContinuousLinearMap.mul ℝ ℂ) volume
      have hη0_smooth : ContDiff ℝ (⊤ : ℕ∞) η0 :=
        hρε_cs.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hG_int.locallyIntegrable hρε_smooth
      have hη0_supp : tsupport η0 ⊆ Ioo (-1 : ℝ) 1 := by
        have hsub : Function.support η0 ⊆ Icc (-(r + ε)) (r + ε) := by
          intro ξ hξ
          by_contra hnot
          apply hξ
          simp only [η0, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
          have hzero_all : ∀ v : ℝ, G v * ρε (ξ - v) = 0 := fun v => by
            by_cases hv : |v| ≤ r
            · have hgt : ε < |ξ - v| := by
                rw [mem_Icc, not_and_or, not_le, not_le] at hnot
                rcases hnot with h1 | h2
                · have := (abs_le.mp hv).1; rw [abs_of_neg (by linarith)]; linarith
                · have := (abs_le.mp hv).2; rw [abs_of_pos (by linarith)]; linarith
              have hnot_re : ξ - v ∉ tsupport ρε := fun h => by
                have := abs_le.mpr (hρε_supp h); linarith
              rw [image_eq_zero_of_notMem_tsupport hnot_re, mul_zero]
            · simp [G, hv]
          simp_rw [hzero_all]
          exact MeasureTheory.integral_zero _ _
        exact (closure_minimal hsub isClosed_Icc).trans fun ξ hξ =>
          ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
      let η : ℝ → ℂ := fun ξ => η0 ξ * Complex.exp (-I * (t₀ : ℂ) * (ξ : ℂ))
      have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η :=
        hη0_smooth.mul (Complex.contDiff_exp.comp
          (contDiff_const.mul Complex.ofRealCLM.contDiff))
      have hη_supp : tsupport η ⊆ Ioo (-1 : ℝ) 1 := by
        refine (closure_minimal (fun ξ hξ => ?_) (isClosed_tsupport η0)).trans hη0_supp
        have hne : η0 ξ ≠ 0 := left_ne_zero_of_mul hξ
        exact subset_closure hne
      have hinv_eq : ∀ s : ℝ,
          invFourier η s = ((r * nu c (r * (s - t₀)) : ℝ) : ℂ) * checkRho (ε * (s - t₀)) := by
        intro s
        unfold invFourier
        have hexp_comb : ∀ ξ : ℝ,
            η ξ * Complex.exp (I * (s : ℂ) * (ξ : ℂ)) =
            ∫ v : ℝ, G v * (ρε (ξ - v) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (ξ : ℂ))) := by
          intro ξ
          dsimp only [η, η0]
          rw [MeasureTheory.convolution_def]
          have hmul_exp : Complex.exp (-I * (t₀ : ℂ) * (ξ : ℂ)) * Complex.exp (I * (s : ℂ) * (ξ : ℂ)) =
              Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (ξ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [mul_assoc, hmul_exp, ← MeasureTheory.integral_mul_const]
          congr 1; ext v; simp [ContinuousLinearMap.mul_apply', mul_assoc]
        simp_rw [hexp_comb]
        have hFub_int : Integrable (fun p : ℝ × ℝ =>
            G p.2 * (ρε (p.1 - p.2) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (p.1 : ℂ))))
            (volume.prod volume) := by
          obtain ⟨M_F, hM_F⟩ := isCompact_Icc.exists_bound_of_continuousOn hF_c
          obtain ⟨M_ρ, hM_ρ⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (hρε_smooth.continuous.continuousOn (s := Icc (-ε) ε))
          have hM_F_nn : 0 ≤ M_F := le_trans (norm_nonneg _) (hM_F 0 ⟨by norm_num, by norm_num⟩)
          have hM_ρ_nn : 0 ≤ M_ρ := le_trans (norm_nonneg _) (hM_ρ 0 ⟨by linarith, by linarith⟩)
          have hbox : Integrable (Set.indicator (Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r)
              (fun _ : ℝ × ℝ => M_F * M_ρ)) (volume.prod volume) := by
            rw [integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
            exact integrableOn_const (hs := by
              rw [Measure.prod_prod]
              exact (ENNReal.mul_lt_top isCompact_Icc.measure_lt_top isCompact_Icc.measure_lt_top).ne)
          refine hbox.mono' ?_ ?_
          · have hmG : AEStronglyMeasurable (fun p : ℝ × ℝ => G p.2) (volume.prod volume) :=
              hG_int.aestronglyMeasurable.comp_snd
            have hmρ : AEStronglyMeasurable (fun p : ℝ × ℝ =>
                ρε (p.1 - p.2) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (p.1 : ℂ))) (volume.prod volume) :=
              ((hρε_smooth.continuous.comp (continuous_fst.sub continuous_snd)).mul
                (Complex.continuous_exp.comp
                  (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)))).aestronglyMeasurable
            exact hmG.mul hmρ
          · filter_upwards with p
            by_cases hp : p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-r) r
            · rw [Set.indicator_of_mem hp]
              have hG_b : ‖G p.2‖ ≤ M_F := by
                have h2 : |p.2| ≤ r := abs_le.mpr hp.2
                simp only [G, h2, ↓reduceIte]
                exact hM_F (p.2 / r) ⟨by rw [le_div_iff₀ hr0]; linarith [hp.2.1],
                  by rw [div_le_iff₀ hr0]; linarith [hp.2.2]⟩
              have hρ_b : ‖ρε (p.1 - p.2)‖ ≤ M_ρ := by
                by_cases hmem : p.1 - p.2 ∈ Icc (-ε) ε
                · exact hM_ρ _ hmem
                · have h0 : ρε (p.1 - p.2) = 0 :=
                    image_eq_zero_of_notMem_tsupport (fun h => hmem (hρε_supp h))
                  rw [h0, norm_zero]; exact hM_ρ_nn
              rw [norm_mul, norm_mul, Complex.norm_exp]
              have hre : (I * ((s - t₀ : ℝ) : ℂ) * (p.1 : ℂ)).re = 0 := by simp
              rw [hre, Real.exp_zero, mul_one]
              exact mul_le_mul hG_b hρ_b (norm_nonneg _) hM_F_nn
            · rw [Set.indicator_of_notMem hp]
              have hzero : G p.2 * (ρε (p.1 - p.2) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (p.1 : ℂ))) = 0 := by
                by_cases h2 : p.2 ∈ Icc (-r) r
                · have h1 : p.1 ∉ Icc (-1 : ℝ) 1 := fun h1 => hp ⟨h1, h2⟩
                  have hgt : ε < |p.1 - p.2| := by
                    rw [mem_Icc, not_and_or, not_le, not_le] at h1
                    rcases h1 with h1 | h1
                    · rw [abs_of_neg (by linarith [h2.1])]; linarith [h2.1]
                    · rw [abs_of_pos (by linarith [h2.2])]; linarith [h2.2]
                  have h0 : ρε (p.1 - p.2) = 0 :=
                    image_eq_zero_of_notMem_tsupport (fun h => by have := abs_le.mpr (hρε_supp h); linarith)
                  rw [h0, zero_mul, mul_zero]
                · have hnot : ¬(|p.2| ≤ r) := fun h => h2 (abs_le.mp h)
                  simp [G, hnot]
              rw [hzero, norm_zero]
        rw [MeasureTheory.integral_integral_swap hFub_int]
        have hinner : ∀ v : ℝ,
            ∫ ξ : ℝ, G v * (ρε (ξ - v) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (ξ : ℂ))) =
            (G v * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ))) * checkRho (ε * (s - t₀)) := by
          intro v
          rw [MeasureTheory.integral_const_mul]
          have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
            (fun ξ : ℝ => ρε ξ * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * ((ξ + v : ℝ) : ℂ))) v
          have hrew : (fun ξ : ℝ => ρε (ξ - v) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (ξ : ℂ))) =
              (fun ξ : ℝ => ρε (ξ - v) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (((ξ - v) + v : ℝ) : ℂ))) := by
            ext ξ; ring_nf
          rw [hrew, hshift]
          have hfac : ∀ u : ℝ,
              ρε u * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * ((u + v : ℝ) : ℂ)) =
              Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ)) *
                (ρε u * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (u : ℂ))) := by
            intro u; push_cast; rw [mul_add, Complex.exp_add]; ring
          simp_rw [hfac]
          rw [MeasureTheory.integral_const_mul]
          have hscale : ∫ u : ℝ, ρε u * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (u : ℂ)) =
              checkRho (ε * (s - t₀)) := by
            dsimp only [ρε, checkRho]
            have hrew2 : (fun u : ℝ => ((ε⁻¹ * ρ (u / ε) : ℝ) : ℂ) *
                Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (u : ℂ))) =
                fun u : ℝ => ((ε⁻¹ : ℝ) : ℂ) * ((ρ (ε⁻¹ * u) : ℂ) *
                  Complex.exp (I * ((ε * (s - t₀) : ℝ) : ℂ) * ((ε⁻¹ * u : ℝ) : ℂ))) := by
              ext u
              have harg : I * ((ε * (s - t₀) : ℝ) : ℂ) * ((ε⁻¹ * u : ℝ) : ℂ) =
                  I * ((s - t₀ : ℝ) : ℂ) * (u : ℂ) := by
                push_cast; field_simp [ne_of_gt hε0]
              rw [harg, div_eq_inv_mul]; push_cast; ring
            rw [hrew2, MeasureTheory.integral_const_mul,
              Measure.integral_comp_mul_left (fun w : ℝ => (ρ w : ℂ) *
                Complex.exp (I * ((ε * (s - t₀) : ℝ) : ℂ) * (w : ℂ))) ε⁻¹]
            rw [inv_inv, abs_of_pos hε0, Complex.real_smul]
            have hcancel : ((ε⁻¹ : ℝ) : ℂ) * ((ε : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hε0), Complex.ofReal_one]
            rw [← mul_assoc, hcancel, one_mul]
          rw [hscale]; ring
        simp_rw [hinner]
        rw [MeasureTheory.integral_mul_const]
        have houter : (2 * π : ℂ)⁻¹ * ∫ v : ℝ, G v * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ)) =
            ((r * nu c (r * (s - t₀)) : ℝ) : ℂ) := by
          have hset : ∫ v : ℝ, G v * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ)) =
              ∫ v in (-r)..r, F c ((v / r : ℝ) : ℂ) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ)) := by
            rw [intervalIntegral.integral_of_le (by linarith)]
            symm
            have hcongr : ∫ v in Ioc (-r) r, G v * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ)) =
                ∫ v in Ioc (-r) r, F c ((v / r : ℝ) : ℂ) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ)) :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv => by
                have habs : |v| ≤ r := abs_le.mpr ⟨le_of_lt hv.1, hv.2⟩
                simp [G, habs]
            rw [← hcongr]
            refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
            have hnot : ¬(|v| ≤ r) ∨ v = -r := by
              by_cases h1 : |v| ≤ r
              · right; have hle := abs_le.mp h1
                by_contra hne; exact hv ⟨lt_of_le_of_ne hle.1 (Ne.symm hne), hle.2⟩
              · left; exact h1
            rcases hnot with h1 | rfl
            · simp [G, h1]
            · simp only [G, abs_neg, abs_of_pos hr0, le_refl, ↓reduceIte, neg_div,
                div_self (ne_of_gt hr0), Complex.ofReal_neg, Complex.ofReal_one]
              have hFneg1 : F c (-1 : ℂ) = 0 := by
                unfold F
                have hcos0 : Complex.cos ((π : ℂ) * (-1 : ℂ) / 2) = 0 := by
                  rw [show (π : ℂ) * (-1 : ℂ) / 2 = -((π : ℂ) / 2) by ring,
                    Complex.cos_neg, Complex.cos_pi_div_two]
                rw [hcos0, mul_zero, zero_div]
              rw [hFneg1, zero_mul]
          rw [hset]
          have hsub := intervalIntegral.integral_comp_mul_left
            (fun x : ℝ => F c (x : ℂ) * Complex.exp (I * ((r * (s - t₀) : ℝ) : ℂ) * (x : ℂ)))
            (a := -r) (b := r) (inv_ne_zero (ne_of_gt hr0))
          have harg_eq : (fun v : ℝ => F c ((v / r : ℝ) : ℂ) * Complex.exp (I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ))) =
              (fun v : ℝ => F c (((r⁻¹ * v : ℝ) : ℂ)) *
                Complex.exp (I * ((r * (s - t₀) : ℝ) : ℂ) * ((r⁻¹ * v : ℝ) : ℂ))) := by
            ext v
            have h1 : v / r = r⁻¹ * v := div_eq_inv_mul v r
            have h2 : I * ((r * (s - t₀) : ℝ) : ℂ) * ((r⁻¹ * v : ℝ) : ℂ) =
                I * ((s - t₀ : ℝ) : ℂ) * (v : ℂ) := by
              push_cast; field_simp [ne_of_gt hr0]
            rw [h1, h2]
          rw [harg_eq, hsub]
          have ha : r⁻¹ * (-r) = -1 := by field_simp [ne_of_gt hr0]
          have hb : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hr0)
          rw [ha, hb, inv_inv, Complex.real_smul, ← mul_assoc,
            mul_comm ((2 * π : ℂ)⁻¹) (r : ℂ), mul_assoc]
          conv_rhs => rw [Complex.ofReal_mul]
          congr 1
          rw [nu_eq_complex_integral hc0 hc1 (r * (s - t₀)), one_div]
        rw [← mul_assoc, houter]
      have h0 := hsupp η hη_smooth hη_supp
      simp_rw [hinv_eq] at h0
      have htrans := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun s : ℝ => ((r * nu c (r * (s - t₀)) : ℝ) : ℂ) * checkRho (ε * (s - t₀)) * (φ s : ℂ)) t₀
      rw [← htrans] at h0
      simpa [add_sub_cancel_right] using h0
    have hnu_r_int : Integrable (fun t : ℝ => r * nu c (r * t)) volume :=
      ((integrable_nu hc0 hc1).comp_mul_left' (ne_of_gt hr0)).const_mul r
    have htend : Tendsto (fun n : ℕ =>
        ∫ t : ℝ, ((r * nu c (r * t) : ℝ) : ℂ) *
          checkRho ((1 / ((n : ℝ) + 2)) * ((1 - r) / 2 * t)) * (φ (t + t₀) : ℂ))
        atTop (𝓝 (∫ t : ℝ, ((r * nu c (r * t) : ℝ) : ℂ) * (φ (t + t₀) : ℂ))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun t => |r * nu c (r * t)| * B) ?_ (hnu_r_int.abs.mul_const B) ?_ ?_
      · intro n
        have hc1_c : Continuous checkRho := by
          have hcont2 : Continuous (fun p : ℝ × ℝ =>
              (ρ p.2 : ℂ) * Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ))) :=
            (Complex.continuous_ofReal.comp hρ_smooth.continuous |>.comp continuous_snd).mul
              (Complex.continuous_exp.comp
                ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
                  (Complex.continuous_ofReal.comp continuous_snd)))
          have heq : checkRho = fun s : ℝ =>
              ∫ u in (-1 : ℝ)..1, (ρ u : ℂ) * Complex.exp (I * (s : ℂ) * (u : ℂ)) := by
            ext s; dsimp only [checkRho]
            rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            symm
            refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
            have h0 : ρ u = 0 := by
              by_contra hne
              have : u ∈ Ioo (-1 : ℝ) 1 := by rw [← hρ_supp]; exact hne
              exact hu (Ioo_subset_Ioc_self this)
            rw [h0, Complex.ofReal_zero, zero_mul]
          rw [heq]
          exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 (-1) 1
        have hm1 : AEStronglyMeasurable (fun t : ℝ =>
            ((r * nu c (r * t) : ℝ) : ℂ) *
              checkRho ((1 / ((n : ℝ) + 2)) * ((1 - r) / 2 * t))) volume :=
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            ((continuous_nu hc0 hc1).comp (continuous_const.mul continuous_id)))).mul
            (hc1_c.comp (continuous_const.mul (continuous_const.mul continuous_id)))).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun t : ℝ => (φ (t + t₀) : ℂ)) volume :=
          Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hmeas.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume t₀))
        exact hm1.mul hm2
      · intro n
        filter_upwards with t
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |r * nu c (r * t)| * ‖checkRho _‖ * |φ (t + t₀)|
            ≤ |r * nu c (r * t)| * 1 * B := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left (hcheckRho_bound _) (abs_nonneg _))
                (hB (t + t₀)) (abs_nonneg _) (by positivity)
          _ = |r * nu c (r * t)| * B := by ring
      · filter_upwards with t
        simpa using ((tendsto_const_nhds (x := ((r * nu c (r * t) : ℝ) : ℂ))).mul
          (hcheckRho_tendsto ((1 - r) / 2 * t))).mul (tendsto_const_nhds (x := (φ (t + t₀) : ℂ)))
    have hconst0 : (fun n : ℕ =>
        ∫ t : ℝ, ((r * nu c (r * t) : ℝ) : ℂ) *
          checkRho ((1 / ((n : ℝ) + 2)) * ((1 - r) / 2 * t)) * (φ (t + t₀) : ℂ)) = fun _ => 0 := by
      ext n
      have hε0 : 0 < (1 - r) / (2 * ((n : ℝ) + 2)) := by positivity
      have hε1 : (1 - r) / (2 * ((n : ℝ) + 2)) < (1 - r) / 2 := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : (2 : ℝ) < 2 * ((n : ℝ) + 2) := by linarith
        exact div_lt_div_of_pos_left (sub_pos.mpr hr1) (by norm_num) h1
      have hrew : ∀ t : ℝ, (1 / ((n : ℝ) + 2)) * ((1 - r) / 2 * t) =
          (1 - r) / (2 * ((n : ℝ) + 2)) * t := fun t => by field_simp
      simp_rw [hrew]
      exact hmoll_zero _ hε0 hε1
    rw [hconst0] at htend
    have hzero_c : ∫ t : ℝ, ((r * nu c (r * t) : ℝ) : ℂ) * (φ (t + t₀) : ℂ) = 0 :=
      tendsto_nhds_unique htend tendsto_const_nhds
    have hint_real : Integrable (fun t : ℝ => (r * nu c (r * t)) * φ (t + t₀)) volume := by
      refine (hnu_r_int.abs.mul_const B).mono'
        (hnu_r_int.aestronglyMeasurable.mul
          (hmeas.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume t₀))) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hB (t + t₀)) (abs_nonneg _)
    have hre := Complex.ofRealCLM.integral_comp_comm hint_real
    have hrew : (fun t : ℝ => Complex.ofRealCLM ((r * nu c (r * t)) * φ (t + t₀))) =
        (fun t : ℝ => ((r * nu c (r * t) : ℝ) : ℂ) * (φ (t + t₀) : ℂ)) := by
      ext t; simp [Complex.ofReal_mul]
    rw [hrew, hzero_c] at hre
    exact Complex.ofReal_eq_zero.mp hre.symm
  -- Step 2: Let r_n = 1 - 1 / (n + 3) → 1⁻ using dominated convergence with uniform 1/t² envelope
  obtain ⟨C_nu, hC_pos, hdecay⟩ := nu_decay_bound hc0 hc1
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_nu hc0 hc1).continuousOn (s := Icc (-2 : ℝ) 2))
  have hM0_nn : 0 ≤ M0 := le_trans (norm_nonneg _) (hM0 0 ⟨by norm_num, by norm_num⟩)
  let dom : ℝ → ℝ := fun t => (if |t| ≤ 2 then M0 else 4 * C_nu / t ^ 2) * B
  have hdom_int : Integrable dom volume := by
    have h1 : IntegrableOn (fun _ : ℝ => M0) (Icc (-2 : ℝ) 2) volume := integrableOn_const
    have h2 : IntegrableOn (fun t : ℝ => 4 * C_nu / t ^ 2) (Ioi 2) volume := by
      have hsub : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioi 2) volume :=
        integrableOn_inv_sq_Ioi.mono_set (Ioi_subset_Ioi (by norm_num))
      have h2_raw : IntegrableOn (fun t : ℝ => (4 * C_nu) * (1 / t ^ 2)) (Ioi 2) volume :=
        hsub.const_mul (4 * C_nu)
      exact h2_raw.congr_fun (fun t _ => by ring) measurableSet_Ioi
    have h3 : IntegrableOn (fun t : ℝ => 4 * C_nu / t ^ 2) (Iio (-2)) volume := by
      have hcomp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi 2) (f := fun t : ℝ => 4 * C_nu / t ^ 2)
      have hpre : (Neg.neg ⁻¹' Ioi (2 : ℝ)) = Iio (-2 : ℝ) := by ext t; simp [lt_neg]
      rw [hpre] at hcomp
      exact (hcomp.mpr h2).congr_fun (fun t _ => by simp) measurableSet_Iio
    have hunion : (Iio (-2 : ℝ) ∪ Icc (-2 : ℝ) 2) ∪ Ioi (2 : ℝ) = univ := by
      ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
      rcases lt_or_ge t (-2) with h | h
      · left; left; exact h
      · rcases le_or_gt t 2 with h' | h'
        · left; right; exact ⟨h, h'⟩
        · right; exact h'
    have hcore : Integrable (fun t : ℝ => if |t| ≤ 2 then M0 else 4 * C_nu / t ^ 2) volume := by
      rw [← integrableOn_univ, ← hunion]
      refine ((h3.congr_fun (fun t ht => ?_) measurableSet_Iio).union
        (h1.congr_fun (fun t ht => ?_) measurableSet_Icc)).union
        (h2.congr_fun (fun t ht => ?_) measurableSet_Ioi)
      · have hnot : ¬(|t| ≤ 2) := by rw [abs_of_neg (by linarith [mem_Iio.mp ht])]; linarith [mem_Iio.mp ht]
        simp [hnot]
      · simp [abs_le.mpr ht]
      · have hnot : ¬(|t| ≤ 2) := by rw [abs_of_pos (by linarith [mem_Ioi.mp ht])]; linarith [mem_Ioi.mp ht]
        simp [hnot]
    exact hcore.mul_const B
  have htend_r : Tendsto (fun n : ℕ =>
      ∫ t : ℝ, ((1 - 1 / ((n : ℝ) + 3)) * nu c ((1 - 1 / ((n : ℝ) + 3)) * t)) * φ (t + t₀))
      atTop (𝓝 (∫ t : ℝ, nu c t * φ (t + t₀))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
    · intro n
      exact ((continuous_const.mul ((continuous_nu hc0 hc1).comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable).mul
        (hmeas.comp_measurePreserving (MeasureTheory.measurePreserving_add_right volume t₀))
    · intro n
      set r : ℝ := 1 - 1 / ((n : ℝ) + 3)
      have hr_lo : (1 : ℝ) / 2 ≤ r := by
        dsimp only [r]; have : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hr_hi : r ≤ 1 := by dsimp only [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
      have hr_pos : 0 < r := by linarith
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr_pos]
      dsimp only [dom]
      have hnu_b : r * |nu c (r * t)| ≤ if |t| ≤ 2 then M0 else 4 * C_nu / t ^ 2 := by
        split_ifs with ht2
        · have hrt2 : r * t ∈ Icc (-2 : ℝ) 2 := by
            have habs : |r * t| ≤ 2 := by
              rw [abs_mul, abs_of_pos hr_pos]; nlinarith [abs_nonneg t]
            exact abs_le.mp habs
          have hb : |nu c (r * t)| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 (r * t) hrt2
          nlinarith
        · have ht_gt : 2 < |t| := lt_of_not_ge ht2
          have hrt_pos : 0 < |r * t| := by
            rw [abs_mul, abs_of_pos hr_pos]; nlinarith
          have hdec : |nu c (r * t)| ≤ C_nu / |r * t| ^ 2 := by
            rcases lt_or_ge (r * t) 0 with hneg | hpos
            · rw [← nu_even c (r * t), abs_of_neg hneg]
              exact hdecay (-(r * t)) (by linarith)
            · have hp : 0 < r * t := lt_of_le_of_ne hpos (fun h => by rw [← h, abs_zero] at hrt_pos; exact lt_irrefl 0 hrt_pos)
              rw [abs_of_pos hp]
              exact hdecay (r * t) hp
          have hrt_ge : |t| / 2 ≤ |r * t| := by
            rw [abs_mul, abs_of_pos hr_pos]; nlinarith
          have hsq : t ^ 2 / 4 ≤ |r * t| ^ 2 := by
            have h1 := sq_le_sq' (by linarith) hrt_ge
            have h2 : (|t| / 2) ^ 2 = t ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
            linarith
          have hdiv : C_nu / |r * t| ^ 2 ≤ 4 * C_nu / t ^ 2 := by
            have ht2_pos : 0 < t ^ 2 := by nlinarith [sq_abs t]
            rw [div_le_div_iff₀ (sq_pos_of_pos hrt_pos) ht2_pos]
            nlinarith
          nlinarith [abs_nonneg (nu c (r * t))]
      exact mul_le_mul hnu_b (hB (t + t₀)) (abs_nonneg _) (by
        split_ifs
        · exact hM0_nn
        · positivity)
    · filter_upwards with t
      have hr_tend : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 3)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub hinv
      have hrt_tend : Tendsto (fun n : ℕ => ((1 : ℝ) - 1 / ((n : ℝ) + 3)) * t) atTop (𝓝 t) := by
        simpa using hr_tend.mul (tendsto_const_nhds (x := t))
      have hnu_tend : Tendsto (fun n : ℕ => nu c ((1 - 1 / ((n : ℝ) + 3)) * t)) atTop (𝓝 (nu c t)) :=
        (continuous_nu hc0 hc1).continuousAt.tendsto.comp hrt_tend
      simpa using (hr_tend.mul hnu_tend).mul (tendsto_const_nhds (x := φ (t + t₀)))
  have hconst_r0 : (fun n : ℕ =>
      ∫ t : ℝ, ((1 - 1 / ((n : ℝ) + 3)) * nu c ((1 - 1 / ((n : ℝ) + 3)) * t)) * φ (t + t₀)) =
      fun _ => 0 := by
    ext n
    have hr0 : 0 < (1 : ℝ) - 1 / ((n : ℝ) + 3) := by
      have : (1 : ℝ) / ((n : ℝ) + 3) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have hr1 : (1 : ℝ) - 1 / ((n : ℝ) + 3) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]
    exact hdil_zero _ hr0 hr1
  rw [hconst_r0] at htend_r
  exact tendsto_nhds_unique htend_r tendsto_const_nhds

/-- **Theorem 1.1 (Distributional Fourier-Support & Arcsine Formulation)**:
For `c ∈ (0, 1)`, let `φ : ℝ → ℝ` satisfy `|φ t| ≤ 1`, `arcsin ∘ φ` globally `c`-Lipschitz
(equivalently, `φ` Lipschitz with `φ(t)^2 + (φ'(t)/c)^2 ≤ 1` a.e.), and distributional
high-pass Fourier support `HasHighPassFourierSupport φ`. Then `|φ t₀| ≤ sin(π c / 2)` for all `t₀`. -/
theorem nonlinear_bohr_favard_fourier {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ : ℝ → ℝ} (hbdd : ∀ t : ℝ, |φ t| ≤ 1)
    (harc : LipschitzWith (Real.toNNReal c) (Real.arcsin ∘ φ))
    (hsupp : HasHighPassFourierSupport φ) (t₀ : ℝ) :
    |φ t₀| ≤ Real.sin (π * c / 2) := by
  obtain ⟨⟨K, hlip⟩, hspeed⟩ := (spherical_speed_iff_arcsin_lipschitz hc0 hbdd).mpr harc
  have horth : ∀ s : ℝ, ∫ t : ℝ, nu c t * φ (t + s) = 0 :=
    integral_nu_shift_eq_zero_of_fourier_support hc0 hc1 hlip.continuous.aestronglyMeasurable hbdd hsupp
  exact nonlinear_bohr_favard hc0 hc1 hlip hbdd hspeed horth t₀

/-! ### Part 3: Distributional Fourier Support of the Extremizer `phiStar c` -/

/-- **Extremizer Fourier Support (Theorem 1.1 Sharpness)**:
For every `c : ℝ`, the extremal sine-triangle wave `phiStar c` has distributional
high-pass Fourier support in `(-∞, -1] ∪ [1, ∞)`. -/
theorem phiStar_fourier_support (c : ℝ) :
    HasHighPassFourierSupport (phiStar c) := by
  classical
  intro η hη hsupp
  have hinv_int : Integrable (invFourier η) volume := integrable_invFourier hη hsupp
  have hprod_int : Integrable (fun t : ℝ => invFourier η t * (phiStar c t : ℂ)) volume := by
    refine hinv_int.norm.mono'
      ((continuous_invFourier hη hsupp).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_cos))))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖invFourier η t‖ * |phiStar c t| ≤ ‖invFourier η t‖ * 1 :=
          mul_le_mul_of_nonneg_left (abs_phiStar_le_one c t) (norm_nonneg _)
      _ = ‖invFourier η t‖ := mul_one _
  have htend_full : Tendsto
      (fun N : ℕ => ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), invFourier η t * (phiStar c t : ℂ))
      atTop (𝓝 (∫ t : ℝ, invFourier η t * (phiStar c t : ℂ))) :=
    intervalIntegral_tendsto_integral hprod_int
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos))
      (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)
  let Q : ℝ → ℂ := fun x =>
    ∫ u in (0 : ℝ)..π, (phiStar c u : ℂ) * Complex.exp (I * (x : ℂ) * (u : ℂ))
  let Q' : ℝ → ℂ := fun x =>
    ∫ u in (0 : ℝ)..π, (phiStar c u : ℂ) * (I * (u : ℂ) * Complex.exp (I * (x : ℂ) * (u : ℂ)))
  have hQ_deriv : ∀ x : ℝ, HasDerivAt Q (Q' x) x := by
    intro x
    let f : ℝ → ℝ → ℂ := fun y u => (phiStar c u : ℂ) * Complex.exp (I * (y : ℂ) * (u : ℂ))
    let f' : ℝ → ℝ → ℂ := fun y u => (phiStar c u : ℂ) * (I * (u : ℂ) * Complex.exp (I * (y : ℂ) * (u : ℂ)))
    have hcont_f_cont : ∀ y, Continuous (f y) := fun y =>
      (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_cos)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    have hcont_f : ∀ y, IntervalIntegrable (f y) volume 0 π := fun y =>
      (hcont_f_cont y).intervalIntegrable 0 π
    have hcont_f' : Continuous (fun u : ℝ => f' x u) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_cos)))).mul
        ((continuous_const.mul Complex.continuous_ofReal).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    have hhas : ∀ u ∈ uIoc (0 : ℝ) π, ∀ y ∈ Metric.ball x 1, HasDerivAt (fun z => f z u) (f' y u) y := by
      intro u _ y _
      have hlin : HasDerivAt (fun w : ℂ => I * w * (u : ℂ)) (I * (u : ℂ)) (y : ℂ) := by
        have h1 := ((hasDerivAt_id (y : ℂ)).const_mul I).mul_const (u : ℂ)
        simpa [mul_assoc] using h1
      have hexp := ((Complex.hasDerivAt_exp _).comp (y : ℂ) hlin).const_mul (phiStar c u : ℂ)
      exact hexp.comp_ofReal.congr_deriv (by ring)
    have hbound : ∀ u ∈ uIoc (0 : ℝ) π, ∀ y ∈ Metric.ball x 1, ‖f' y u‖ ≤ π := by
      intro u hu y _
      rw [uIoc_of_le (le_of_lt Real.pi_pos)] at hu
      dsimp only [f']
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
        Complex.norm_exp, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu.1]
      have hre : (I * (y : ℂ) * (u : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, one_mul, mul_one]
      calc |phiStar c u| * u ≤ 1 * π := mul_le_mul (abs_phiStar_le_one c u) hu.2 (le_of_lt hu.1) zero_le_one
        _ = π := one_mul _
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun y => (hcont_f_cont y).aestronglyMeasurable)
      (hcont_f x)
      hcont_f'.aestronglyMeasurable
      (Eventually.of_forall fun u hu => hbound u hu)
      intervalIntegrable_const
      (Eventually.of_forall fun u hu => hhas u hu)).2
  have hQ'_cont : Continuous Q' := by
    have hcont2 : Continuous (fun p : ℝ × ℝ =>
        (phiStar c p.2 : ℂ) * (I * (p.2 : ℂ) * Complex.exp (I * (p.1 : ℂ) * (p.2 : ℂ)))) :=
      ((Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_cos)))).comp continuous_snd).mul
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
              (Complex.continuous_ofReal.comp continuous_snd))))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 π
  let denom : ℝ → ℂ := fun x =>
    (2 : ℂ) * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * Complex.cos ((π : ℂ) * (x : ℂ) / 2)
  let g : ℝ → ℂ := fun x => if x ∈ tsupport η then η x * Q x / denom x else 0
  have hcos_ne : ∀ x ∈ tsupport η, denom x ≠ 0 := by
    intro x hx
    have hIoo := hsupp hx
    dsimp only [denom]
    have hcos_pos : 0 < Real.cos (π * x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hIoo.1, Real.pi_pos], by nlinarith [hIoo.2, Real.pi_pos]⟩
    have hcos_c : Complex.cos ((π : ℂ) * (x : ℂ) / 2) = (Real.cos (π * x / 2) : ℂ) := by
      rw [Complex.ofReal_cos]; push_cast; ring
    rw [hcos_c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos))
  have hg_eq : ∀ x : ℝ, g x = η x * Q x / denom x := by
    intro x
    dsimp only [g]
    split_ifs with hx
    · rfl
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_div]
  have hdenom_deriv : ∀ x : ℝ, HasDerivAt denom
      ((2 : ℂ) * (I * (π / 2 : ℂ)) * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * Complex.cos ((π : ℂ) * (x : ℂ) / 2) +
        (2 : ℂ) * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * (-Complex.sin ((π : ℂ) * (x : ℂ) / 2) * (π / 2 : ℂ))) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (2 : ℂ) * Complex.exp (I * ((π * y / 2 : ℝ) : ℂ)))
        ((2 : ℂ) * (I * (π / 2 : ℂ)) * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ))) x := by
      have hlin : HasDerivAt (fun w : ℂ => I * ((π : ℂ) * w / 2)) (I * (π / 2 : ℂ)) (x : ℂ) := by
        have h0 := (((hasDerivAt_id (x : ℂ)).const_mul (π : ℂ)).div_const (2 : ℂ)).const_mul I
        exact h0.congr_deriv (by ring)
      have hexp := ((Complex.hasDerivAt_exp _).comp (x : ℂ) hlin).const_mul (2 : ℂ)
      have hrew : (fun y : ℝ => (2 : ℂ) * Complex.exp (I * ((π : ℂ) * (y : ℂ) / 2))) =
          (fun y : ℝ => (2 : ℂ) * Complex.exp (I * ((π * y / 2 : ℝ) : ℂ))) := by
        ext y; push_cast; rfl
      rw [← hrew]
      exact hexp.comp_ofReal.congr_deriv (by push_cast; ring)
    have h2 : HasDerivAt (fun y : ℝ => Complex.cos ((π : ℂ) * (y : ℂ) / 2))
        (-Complex.sin ((π : ℂ) * (x : ℂ) / 2) * (π / 2 : ℂ)) x := by
      have hlin : HasDerivAt (fun w : ℂ => (π : ℂ) * w / 2) (π / 2 : ℂ) (x : ℂ) :=
        (((hasDerivAt_id (x : ℂ)).const_mul (π : ℂ)).div_const (2 : ℂ)).congr_deriv (by ring)
      exact ((Complex.hasDerivAt_cos _).comp (x : ℂ) hlin).comp_ofReal
    exact (h1.mul h2).congr_deriv (by ring)
  let denom' : ℝ → ℂ := fun x =>
    (2 : ℂ) * (I * (π / 2 : ℂ)) * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * Complex.cos ((π : ℂ) * (x : ℂ) / 2) +
      (2 : ℂ) * Complex.exp (I * ((π * x / 2 : ℝ) : ℂ)) * (-Complex.sin ((π : ℂ) * (x : ℂ) / 2) * (π / 2 : ℂ))
  have hdenom'_cont : Continuous denom' := by
    dsimp only [denom']
    have h1 : Continuous (fun x : ℝ => Complex.exp (I * ((π * x / 2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).div_const 2)))
    have h2 : Continuous (fun x : ℝ => Complex.cos ((π : ℂ) * (x : ℂ) / 2)) :=
      Complex.continuous_cos.comp
        ((continuous_const.mul Complex.continuous_ofReal).div_const 2)
    have h3 : Continuous (fun x : ℝ => Complex.sin ((π : ℂ) * (x : ℂ) / 2)) :=
      Complex.continuous_sin.comp
        ((continuous_const.mul Complex.continuous_ofReal).div_const 2)
    exact ((continuous_const.mul h1).mul h2).add ((continuous_const.mul h1).mul (h3.neg.mul continuous_const))
  have hdenom_cont : Continuous denom := by
    dsimp only [denom]
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_id).div_const 2))))).mul
      (Complex.continuous_cos.comp ((continuous_const.mul Complex.continuous_ofReal).div_const 2))
  let g' : ℝ → ℂ := fun x =>
    if x ∈ tsupport η then
      ((deriv η x * Q x + η x * Q' x) * denom x - (η x * Q x) * denom' x) / (denom x) ^ 2
    else 0
  have hg_deriv : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x _
    by_cases hx : x ∈ tsupport η
    · have hne : denom x ≠ 0 := hcos_ne x hx
      have hnum : HasDerivAt (fun y => η y * Q y) (deriv η x * Q x + η x * Q' x) x :=
        ((hη.differentiable (by decide) x).hasDerivAt).mul (hQ_deriv x)
      have hdiv := hnum.div (hdenom_deriv x) hne
      have heq_f : g = fun y => η y * Q y / denom y := funext hg_eq
      rw [heq_f]; simp only [g', hx, ↓reduceIte]; exact hdiv
    · have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
      have hev : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        have hynot : y ∉ tsupport η := hy
        simp [g, hynot]
      have h0 : HasDerivAt g 0 x := (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
      simpa [g', hx] using h0
  have hg'_cont : ContinuousOn g' (Icc (-1 : ℝ) 1) := by
    have hcont_at : ∀ x : ℝ, ContinuousAt g' x := by
      intro x
      by_cases hx : x ∈ tsupport η
      · have hne : denom x ≠ 0 := hcos_ne x hx
        have hopen_ne : IsOpen {y : ℝ | denom y ≠ 0} := isOpen_ne_fun hdenom_cont continuous_const
        have hev : g' =ᶠ[𝓝 x] fun y =>
            ((deriv η y * Q y + η y * Q' y) * denom y - (η y * Q y) * denom' y) / (denom y) ^ 2 := by
          filter_upwards [hopen_ne.mem_nhds hne] with y hy
          dsimp only [g']
          split_ifs with hyt
          · rfl
          · obtain ⟨h0, hd0⟩ := deriv_zero_outside_tsupport hyt
            simp [h0, hd0]
        have hcont_raw : ContinuousAt (fun y =>
            ((deriv η y * Q y + η y * Q' y) * denom y - (η y * Q y) * denom' y) / (denom y) ^ 2) x := by
          have hQ_cont : Continuous Q := continuous_iff_continuousAt.mpr fun y => (hQ_deriv y).continuousAt
          have hη'_cont : Continuous (deriv η) := (contDiff_deriv_top hη).continuous
          exact (((((hη'_cont.mul hQ_cont).add (hη.continuous.mul hQ'_cont)).mul hdenom_cont).sub
            ((hη.continuous.mul hQ_cont).mul hdenom'_cont)).continuousAt).div
            ((hdenom_cont.pow 2).continuousAt) (pow_ne_zero 2 hne)
        exact hcont_raw.congr hev.symm
      · have hopen : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
        have hev : g' =ᶠ[𝓝 x] 0 := by
          filter_upwards [hopen.mem_nhds hx] with y hy
          have hynot : y ∉ tsupport η := hy
          simp [g', hynot]
        exact continuousAt_const.congr hev.symm
    exact (continuous_iff_continuousAt.mpr hcont_at).continuousOn
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := fun x hx =>
    (hg_deriv x hx).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (hM₀ 0 ⟨by norm_num, by norm_num⟩)
  have hM₁_nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 0 ⟨by norm_num, by norm_num⟩)
  have htrunc_eq : ∀ N : ℕ, 1 ≤ N →
      ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), invFourier η t * (phiStar c t : ℂ) =
      (2 * π : ℂ)⁻¹ * ((-1 : ℂ) ^ N * (-2 * I)) *
        ∫ x in (-1 : ℝ)..1, g x * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew_int : ∀ t : ℝ, invFourier η t * (phiStar c t : ℂ) =
        (2 * π : ℂ)⁻¹ * ∫ x in (-1 : ℝ)..1,
          (η x * Complex.exp (I * (t : ℂ) * (x : ℂ))) * (phiStar c t : ℂ) := by
      intro t
      rw [invFourier_eq_intervalIntegral hsupp t, mul_assoc, ← intervalIntegral.integral_mul_const]
    simp_rw [hrew_int]
    rw [intervalIntegral.integral_const_mul]
    have hcont2 : ContinuousOn (Function.uncurry fun t x : ℝ =>
        (η x * Complex.exp (I * (t : ℂ) * (x : ℂ))) * (phiStar c t : ℂ))
        (Icc (-((N : ℝ) * π)) ((N : ℝ) * π) ×ˢ Icc (-1 : ℝ) 1) :=
      (((hη.continuous.comp continuous_snd).mul
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp continuous_snd)))).mul
        (Complex.continuous_ofReal.comp
          ((Real.continuous_sin.comp (continuous_const.mul
            (Real.continuous_arcsin.comp Real.continuous_cos))).comp continuous_fst))).continuousOn
    rw [intervalIntegral_swap_continuousOn (by nlinarith [Real.pi_pos]) (by norm_num) hcont2]
    have hinner_split : ∀ x ∈ Icc (-1 : ℝ) 1,
        ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π),
          (η x * Complex.exp (I * (t : ℂ) * (x : ℂ))) * (phiStar c t : ℂ) =
        ((-1 : ℂ) ^ N * (-2 * I)) * (g x * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))) := by
      intro x _
      have hpull : (fun t : ℝ => (η x * Complex.exp (I * (t : ℂ) * (x : ℂ))) * (phiStar c t : ℂ)) =
          (fun t : ℝ => η x * ((phiStar c t : ℂ) * Complex.exp (I * (x : ℂ) * (t : ℂ)))) := by
        ext t; ring_nf
      rw [hpull, intervalIntegral.integral_const_mul]
      have hsum_pieces :
          ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π),
            (phiStar c t : ℂ) * Complex.exp (I * (x : ℂ) * (t : ℂ)) =
          ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            ((-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m) * Q x := by
        have hstep : ∀ k : ℕ,
            ∫ t in (-((k : ℝ) * π))..((k : ℝ) * π),
              (phiStar c t : ℂ) * Complex.exp (I * (x : ℂ) * (t : ℂ)) =
            ∑ m ∈ Finset.Ico (-(k : ℤ)) (k : ℤ),
              ∫ t in ((m : ℝ) * π)..(((m + 1 : ℤ) : ℝ) * π),
                (phiStar c t : ℂ) * Complex.exp (I * (x : ℂ) * (t : ℂ)) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have hcont_t : Continuous (fun t : ℝ =>
                (phiStar c t : ℂ) * Complex.exp (I * (x : ℂ) * (t : ℂ))) :=
              (Complex.continuous_ofReal.comp
                (Real.continuous_sin.comp (continuous_const.mul
                  (Real.continuous_arcsin.comp Real.continuous_cos)))).mul
                (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
            have hsplit_set : Finset.Ico (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
                insert (-((k + 1 : ℕ) : ℤ)) (insert (k : ℤ) (Finset.Ico (-(k : ℤ)) (k : ℤ))) := by
              ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit_set, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            have h1 := (intervalIntegral.integral_add_adjacent_intervals
              (hcont_t.intervalIntegrable (μ := volume) (-(((k + 1 : ℕ) : ℝ) * π)) (-((k : ℝ) * π)))
              (hcont_t.intervalIntegrable (μ := volume) (-((k : ℝ) * π)) ((k : ℝ) * π))).symm
            have h2 := (intervalIntegral.integral_add_adjacent_intervals
              (hcont_t.intervalIntegrable (μ := volume) (-(((k + 1 : ℕ) : ℝ) * π)) ((k : ℝ) * π))
              (hcont_t.intervalIntegrable (μ := volume) ((k : ℝ) * π) (((k + 1 : ℕ) : ℝ) * π))).symm
            rw [h2, h1, ih]
            have ha1 : -(((k + 1 : ℕ) : ℝ)) * π = -(((k + 1 : ℕ) : ℝ) * π) := by ring
            have ha2 : (((-((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) * π) = -((k : ℝ) * π) := by push_cast; ring
            have hb1 : (((k : ℤ) : ℝ) * π) = (k : ℝ) * π := by push_cast; rfl
            have hb2 : ((((k : ℤ) + 1 : ℤ) : ℝ) * π) = ((k + 1 : ℕ) : ℝ) * π := by push_cast; ring
            rw [Int.cast_neg, Int.cast_natCast, ha1, ha2, hb1, hb2]; ring
        rw [hstep N]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun t : ℝ => (phiStar c t : ℂ) * Complex.exp (I * (x : ℂ) * (t : ℂ)))
          ((m : ℝ) * π) (a := 0) (b := π)
        have hb : (m : ℝ) * π + π = (((m + 1 : ℤ) : ℝ) * π) := by push_cast; ring
        rw [add_zero, hb] at hcomp
        rw [← hcomp]
        have hpiece : ∀ u : ℝ,
            (phiStar c ((m : ℝ) * π + u) : ℂ) * Complex.exp (I * (x : ℂ) * (((m : ℝ) * π + u : ℝ) : ℂ)) =
            ((-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m) *
              ((phiStar c u : ℂ) * Complex.exp (I * (x : ℂ) * (u : ℂ))) := by
          intro u
          rw [phiStar_add_int_mul_pi]
          have hpow1 : (((-1 : ℝ) ^ m : ℝ) : ℂ) = (-1 : ℂ) ^ m := by
            rcases Int.even_or_odd m with hm | hm
            · rw [hm.neg_one_zpow, hm.neg_one_zpow, Complex.ofReal_one]
            · rw [hm.neg_one_zpow, hm.neg_one_zpow, Complex.ofReal_neg, Complex.ofReal_one]
          have hexp_m : Complex.exp (I * (x : ℂ) * (((m : ℝ) * π + u : ℝ) : ℂ)) =
              (Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m * Complex.exp (I * (x : ℂ) * (u : ℂ)) := by
            rw [← Complex.exp_intCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
          have hmul_zpow : (-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m =
              (-1 : ℂ) ^ m * (Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m := by
            rw [neg_eq_neg_one_mul, mul_zpow]
          rw [Complex.ofReal_mul, hpow1, hexp_m, hmul_zpow]; ring
        simp_rw [hpiece]
        rw [intervalIntegral.integral_const_mul]
      rw [hsum_pieces, ← Finset.sum_mul]
      by_cases hx : x ∈ tsupport η
      · have hne : denom x ≠ 0 := hcos_ne x hx
        have hgc := geom_sum_cancel N x
        change denom x * ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
            (-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m =
          (-1 : ℂ) ^ N * (-2 * I * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))) at hgc
        rw [hg_eq x]
        calc η x * ((∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
                (-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m) * Q x)
            = (η x * Q x / denom x) * (denom x * ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
                (-Complex.exp (I * (π : ℂ) * (x : ℂ))) ^ m) := by field_simp [hne]
          _ = (η x * Q x / denom x) *
                ((-1 : ℂ) ^ N * (-2 * I * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ)))) := by rw [hgc]
          _ = (-1 : ℂ) ^ N * (-2 * I) * (η x * Q x / denom x * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))) := by ring
      · have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [hg_eq x, h0]; simp
    have hcongr := intervalIntegral.integral_congr (μ := volume) (a := (-1 : ℝ)) (b := 1) fun x hx =>
      hinner_split x (by rwa [uIcc_of_le (by norm_num)] at hx)
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  have htend_zero : Tendsto
      (fun N : ℕ => ∫ t in (-((N : ℝ) * π))..((N : ℝ) * π), invFourier η t * (phiStar c t : ℂ))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (M₀ + M₁) / (π ^ 2 * ε))
    refine ⟨max 1 N₀, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNN₀ : N₀ ≤ N := le_trans (le_max_right _ _) hN
    rw [htrunc_eq N hN1, dist_zero_right]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hω_pos : 0 < (N : ℝ) * π := mul_pos hN_pos Real.pi_pos
    have hsin_b := norm_integral_mul_sin_le hω_pos hM₀_nn hM₁_nn hg_deriv hg'_cont hM₀ hM₁
    have hcast_eq : (fun x : ℝ => g x * Complex.sin ((N : ℂ) * (π : ℂ) * (x : ℂ))) =
        (fun x : ℝ => g x * Complex.sin ((((N : ℝ) * π : ℝ) : ℂ) * (x : ℂ))) := by
      ext x; push_cast; rfl
    rw [hcast_eq, norm_mul, norm_mul, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have h1 : (2 * π)⁻¹ * 2 * ‖∫ x in (-1 : ℝ)..1, g x * Complex.sin ((((N : ℝ) * π : ℝ) : ℂ) * (x : ℂ))‖ ≤
        2 * (M₀ + M₁) / (π ^ 2 * (N : ℝ)) := by
      have hsimp : (2 * π)⁻¹ * 2 * (2 * (M₀ + M₁) / ((N : ℝ) * π)) = 2 * (M₀ + M₁) / (π ^ 2 * (N : ℝ)) := by
        field_simp [Real.pi_ne_zero, ne_of_gt hN_pos]
      rw [← hsimp]
      exact mul_le_mul_of_nonneg_left hsin_b (by positivity)
    calc (2 * π)⁻¹ * 2 * ‖∫ x in (-1 : ℝ)..1, g x * Complex.sin ((((N : ℝ) * π : ℝ) : ℂ) * (x : ℂ))‖
        ≤ 2 * (M₀ + M₁) / (π ^ 2 * (N : ℝ)) := h1
      _ < ε := by
        rw [div_lt_iff₀ (by positivity : 0 < π ^ 2 * (N : ℝ))]
        have hlt : 2 * (M₀ + M₁) / (π ^ 2 * ε) < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hNN₀)
        rw [div_lt_iff₀ (by positivity : 0 < π ^ 2 * ε)] at hlt
        linarith
  exact tendsto_nhds_unique htend_full htend_zero

end NonlinearBohrFavard

end
