module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

@[expose] public section

/-!
# Spherical Geodesic Geometry and Orthogonal Projection Identities in Hilbert Spaces

This module establishes the infinite-dimensional Hilbert-space geometric lemmas
used to pass from the Nonlinear Bohr–Favard inequality to Theorems 2, 3, 4, and
Corollary 5:

1. `dS x y = arccos(Re ⟪x, y⟫_ℂ)` satisfies the spherical triangle inequality
   `dS x z ≤ dS x y + dS y z` on the unit sphere `S(H)` of any complex Hilbert space.
2. Exact chord-to-arc identity `dS x y = 2 arcsin(‖x - y‖ / 2)` for unit vectors.
3. Exact projection norm identity `‖P - Q‖ = max ‖P (1 - Q)‖ ‖(1 - P) Q‖`.
4. Exact algebraic `sin 2Θ` identity `4 (P Q (1 - P)) (P Q (1 - P))^* = 4 T (1 - T)`
   where `T = P (1 - Q) P`.
5. Geodesic angle triangle inequality (`proj_angle_triangle`): for orthogonal
   projections `P₀, P₁, P₂` with `arcsin ‖P₀ - P₁‖ + arcsin ‖P₁ - P₂‖ ≤ π / 2`,
   `arcsin ‖P₀ - P₂‖ ≤ arcsin ‖P₀ - P₁‖ + arcsin ‖P₁ - P₂‖`.
-/

noncomputable section

open Real Complex InnerProductSpace
open scoped Real InnerProductSpace

namespace NonlinearBohrFavard

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Spherical geodesic distance `d_S(x, y) = arccos(Re ⟪x, y⟫_ℂ)` on a complex inner product space. -/
def dS (x y : H) : ℝ := Real.arccos (RCLike.re ⟪x, y⟫_ℂ)

lemma re_inner_le_one {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -1 ≤ RCLike.re ⟪x, y⟫_ℂ ∧ RCLike.re ⟪x, y⟫_ℂ ≤ 1 := by
  have hcs : ‖⟪x, y⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      _ = 1 := by rw [hx, hy, mul_one]
  have habs : |RCLike.re ⟪x, y⟫_ℂ| ≤ 1 :=
    le_trans (Complex.abs_re_le_norm _) hcs
  exact abs_le.mp habs

lemma cos_dS {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    Real.cos (dS x y) = RCLike.re ⟪x, y⟫_ℂ := by
  unfold dS
  have h := re_inner_le_one hx hy
  exact Real.cos_arccos h.1 h.2

lemma dS_nonneg (x y : H) : 0 ≤ dS x y := Real.arccos_nonneg _

lemma dS_le_pi (x y : H) : dS x y ≤ π := Real.arccos_le_pi _

lemma dS_symm (x y : H) : dS x y = dS y x := by
  unfold dS
  rw [inner_re_symm]

/-- Exact chord-to-arc identity: `d_S(x, y) = 2 arcsin(‖x - y‖ / 2)` for unit vectors. -/
theorem dS_eq_two_arcsin {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dS x y = 2 * Real.arcsin (‖x - y‖ / 2) := by
  have hnorm_sq : ‖x - y‖ ^ 2 = 2 - 2 * RCLike.re ⟪x, y⟫_ℂ := by
    rw [@norm_sub_sq ℂ H _ _ _ x y, hx, hy]
    ring
  have hbound : ‖x - y‖ / 2 ≤ 1 := by
    have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    linarith
  have hnonneg : 0 ≤ ‖x - y‖ / 2 := by positivity
  set θ : ℝ := Real.arcsin (‖x - y‖ / 2)
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hnonneg
  have hθpi : θ ≤ π / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ = ‖x - y‖ / 2 := Real.sin_arcsin (by linarith) hbound
  have hcos2 : Real.cos (2 * θ) = RCLike.re ⟪x, y⟫_ℂ := by
    have hcs := Real.sin_sq_add_cos_sq θ
    rw [Real.cos_two_mul']
    have hsq : (‖x - y‖ / 2) ^ 2 = (1 - RCLike.re ⟪x, y⟫_ℂ) / 2 := by
      have : (‖x - y‖ / 2) ^ 2 = ‖x - y‖ ^ 2 / 4 := by ring
      rw [this, hnorm_sq]; ring
    nlinarith [hsinθ]
  unfold dS
  rw [← hcos2, Real.arccos_cos (by linarith) (by linarith)]

/-- Elementary 3-line spherical triangle inequality on the unit sphere `S(H)` of any
complex inner product space. -/
theorem dS_triangle {x y z : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    dS x z ≤ dS x y + dS y z := by
  set α : ℝ := dS x y
  set β : ℝ := dS y z
  have hα0 : 0 ≤ α := dS_nonneg x y
  have hβ0 : 0 ≤ β := dS_nonneg y z
  by_cases hsum : π ≤ α + β
  · exact le_trans (dS_le_pi x z) hsum
  · push_neg at hsum
    set x_perp : H := x - (Real.cos α : ℂ) • y
    set z_perp : H := z - (Real.cos β : ℂ) • y
    have hre_xy : RCLike.re ⟪x, y⟫_ℂ = Real.cos α := (cos_dS hx hy).symm
    have hre_yz : RCLike.re ⟪y, z⟫_ℂ = Real.cos β := (cos_dS hy hz).symm
    have hre_zy : RCLike.re ⟪z, y⟫_ℂ = Real.cos β := by rw [inner_re_symm]; exact hre_yz
    have hre_ofReal_mul : ∀ (r : ℝ) (w : ℂ), RCLike.re ((r : ℂ) * w) = r * RCLike.re w := by
      intro r w
      change ((r : ℂ) * w).re = r * w.re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hx_perp_norm : ‖x_perp‖ ^ 2 = Real.sin α ^ 2 := by
      simp only [x_perp]
      rw [@norm_sub_sq ℂ H _ _ _ x ((Real.cos α : ℂ) • y), norm_smul, Complex.norm_real,
        Real.norm_eq_abs, hx, hy, mul_one, sq_abs, inner_smul_right, hre_ofReal_mul, hre_xy]
      have hcs := Real.sin_sq_add_cos_sq α
      nlinarith
    have hz_perp_norm : ‖z_perp‖ ^ 2 = Real.sin β ^ 2 := by
      simp only [z_perp]
      rw [@norm_sub_sq ℂ H _ _ _ z ((Real.cos β : ℂ) • y), norm_smul, Complex.norm_real,
        Real.norm_eq_abs, hz, hy, mul_one, sq_abs, inner_smul_right, hre_ofReal_mul, hre_zy]
      have hcs := Real.sin_sq_add_cos_sq β
      nlinarith
    have hsinα_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (dS_le_pi x y)
    have hsinβ_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (dS_le_pi y z)
    have hx_norm_eq : ‖x_perp‖ = Real.sin α := by
      nlinarith [norm_nonneg x_perp, hx_perp_norm]
    have hz_norm_eq : ‖z_perp‖ = Real.sin β := by
      nlinarith [norm_nonneg z_perp, hz_perp_norm]
    have hinner_split :
        RCLike.re ⟪x, z⟫_ℂ = Real.cos α * Real.cos β + RCLike.re ⟪x_perp, z_perp⟫_ℂ := by
      have h1 : ⟪x_perp, z_perp⟫_ℂ =
          ⟪x, z⟫_ℂ - (Real.cos β : ℂ) * ⟪x, y⟫_ℂ - (Real.cos α : ℂ) * ⟪y, z⟫_ℂ +
            (Real.cos α : ℂ) * (Real.cos β : ℂ) * ⟪y, y⟫_ℂ := by
        simp only [x_perp, z_perp, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal]
        ring
      have hyy : ⟪y, y⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hy]; simp
      rw [h1, hyy, mul_one]
      have hre1 : RCLike.re ((Real.cos β : ℂ) * ⟪x, y⟫_ℂ) = Real.cos β * Real.cos α := by
        rw [hre_ofReal_mul, hre_xy]
      have hre2 : RCLike.re ((Real.cos α : ℂ) * ⟪y, z⟫_ℂ) = Real.cos α * Real.cos β := by
        rw [hre_ofReal_mul, hre_yz]
      have hre3 : RCLike.re ((Real.cos α : ℂ) * (Real.cos β : ℂ)) = Real.cos α * Real.cos β := by
        rw [hre_ofReal_mul]; rfl
      simp only [map_add, map_sub]
      rw [hre1, hre2, hre3]
      ring
    have hcs_perp : -(Real.sin α * Real.sin β) ≤ RCLike.re ⟪x_perp, z_perp⟫_ℂ := by
      have h1 : |RCLike.re ⟪x_perp, z_perp⟫_ℂ| ≤ ‖x_perp‖ * ‖z_perp‖ :=
        le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm x_perp z_perp)
      rw [hx_norm_eq, hz_norm_eq] at h1
      exact (abs_le.mp h1).1
    have hcos_le : Real.cos (α + β) ≤ RCLike.re ⟪x, z⟫_ℂ := by
      rw [Real.cos_add, hinner_split]
      linarith
    calc dS x z = Real.arccos (RCLike.re ⟪x, z⟫_ℂ) := rfl
      _ ≤ Real.arccos (Real.cos (α + β)) := Real.arccos_le_arccos hcos_le
      _ = α + β := Real.arccos_cos (by linarith) (le_of_lt hsum)

/-- Reverse spherical triangle inequality for `arcsin(Re ⟪x, u⟫_ℂ)`. -/
theorem abs_arcsin_sub_le_dS {x₁ x₂ u : H} (hx₁ : ‖x₁‖ = 1) (hx₂ : ‖x₂‖ = 1) (hu : ‖u‖ = 1) :
    |Real.arcsin (RCLike.re ⟪x₁, u⟫_ℂ) - Real.arcsin (RCLike.re ⟪x₂, u⟫_ℂ)| ≤ dS x₁ x₂ := by
  have harc : ∀ t : ℝ, Real.arcsin t = π / 2 - Real.arccos t := fun t => by
    unfold Real.arccos; ring
  rw [harc, harc]
  have hsub : (π / 2 - Real.arccos (RCLike.re ⟪x₁, u⟫_ℂ)) -
      (π / 2 - Real.arccos (RCLike.re ⟪x₂, u⟫_ℂ)) = dS x₂ u - dS x₁ u := by
    unfold dS; ring
  rw [hsub, abs_le]
  constructor
  · have h1 := dS_triangle hx₁ hx₂ hu
    linarith
  · have h2 := dS_triangle hx₂ hx₁ hu
    rw [dS_symm x₂ x₁] at h2
    linarith

/-! ### Orthogonal projection identities on a Hilbert space -/

section Projections

variable [CompleteSpace H]

/-- An orthogonal projection `P : H →L[ℂ] H` satisfies `P * P = P` and `P† = P`. -/
structure IsOrthoProj (P : H →L[ℂ] H) : Prop where
  idem : P * P = P
  selfAdj : ContinuousLinearMap.adjoint P = P

lemma IsOrthoProj.one_sub {P : H →L[ℂ] H} (hP : IsOrthoProj P) :
    IsOrthoProj (1 - P) where
  idem := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hP.idem]
    abel
  selfAdj := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hP.selfAdj]

lemma IsOrthoProj.pythagoras {P : H →L[ℂ] H} (hP : IsOrthoProj P) (x : H) :
    ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth : ⟪P x, (1 - P) x⟫_ℂ = 0 := by
    have h1 : ⟪P x, (1 - P) x⟫_ℂ = ⟪x, (ContinuousLinearMap.adjoint P) ((1 - P) x)⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right P x ((1 - P) x)).symm
    rw [h1, hP.selfAdj]
    have hcomp : P ((1 - P) x) = (P * (1 - P)) x := rfl
    rw [hcomp, mul_sub, mul_one, hP.idem, sub_self]
    simp
  have hsum : P x + (1 - P) x = x := by
    change P x + (x - P x) = x; abel
  calc ‖P x‖ ^ 2 + ‖(1 - P) x‖ ^ 2
      = ‖P x + (1 - P) x‖ ^ 2 := by
        rw [@norm_add_sq ℂ H _ _ _ (P x) ((1 - P) x), horth]; simp
    _ = ‖x‖ ^ 2 := by rw [hsum]

lemma IsOrthoProj.norm_le_one {P : H →L[ℂ] H} (hP : IsOrthoProj P) (x : H) :
    ‖P x‖ ≤ ‖x‖ := by
  have h := hP.pythagoras x
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖(1 - P) x‖]
  nlinarith [norm_nonneg (P x), norm_nonneg x]

lemma IsOrthoProj.opNorm_le_one {P : H →L[ℂ] H} (hP : IsOrthoProj P) : ‖P‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa using hP.norm_le_one x

/-- Exact operator norm identity for the difference of two orthogonal projections:
`‖P - Q‖ = max ‖P (1 - Q)‖ ‖(1 - P) Q‖`. -/
theorem norm_sub_proj_eq_max {P Q : H →L[ℂ] H} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    ‖P - Q‖ = max ‖P * (1 - Q)‖ ‖(1 - P) * Q‖ := by
  have h1 : ∀ x : H, ‖(P - Q) x‖ ^ 2 = ‖(P * (1 - Q)) x‖ ^ 2 + ‖((1 - P) * Q) x‖ ^ 2 := by
    intro x
    have hsplit : (P - Q) x = (P * (1 - Q)) x - ((1 - P) * Q) x := by
      have hop : P - Q = P * (1 - Q) - (1 - P) * Q := by
        rw [mul_sub, sub_mul, mul_one, one_mul]; abel
      rw [hop]; rfl
    have horth : ⟪(P * (1 - Q)) x, ((1 - P) * Q) x⟫_ℂ = 0 := by
      have h1 : ⟪P ((1 - Q) x), (1 - P) (Q x)⟫_ℂ =
          ⟪(1 - Q) x, (ContinuousLinearMap.adjoint P) ((1 - P) (Q x))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right P _ _).symm
      change ⟪P ((1 - Q) x), (1 - P) (Q x)⟫_ℂ = 0
      rw [h1, hP.selfAdj]
      have hcomp : P ((1 - P) (Q x)) = (P * (1 - P)) (Q x) := rfl
      rw [hcomp, mul_sub, mul_one, hP.idem, sub_self]
      simp
    rw [hsplit, @norm_sub_sq ℂ H _ _ _ ((P * (1 - Q)) x) (((1 - P) * Q) x), horth]; simp
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) (le_max_left _ _))
    intro x
    set M : ℝ := max ‖P * (1 - Q)‖ ‖(1 - P) * Q‖
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
    have hA : ‖(P * (1 - Q)) x‖ ≤ M * ‖(1 - Q) x‖ := by
      have heq : (P * (1 - Q)) x = (P * (1 - Q)) ((1 - Q) x) := by
        change (P * (1 - Q)) x = (P * (1 - Q) * (1 - Q)) x
        rw [mul_assoc, hQ.one_sub.idem]
      rw [heq]
      calc ‖(P * (1 - Q)) ((1 - Q) x)‖ ≤ ‖P * (1 - Q)‖ * ‖(1 - Q) x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖(1 - Q) x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hB : ‖((1 - P) * Q) x‖ ≤ M * ‖Q x‖ := by
      have heq : ((1 - P) * Q) x = ((1 - P) * Q) (Q x) := by
        change ((1 - P) * Q) x = ((1 - P) * Q * Q) x
        rw [mul_assoc, hQ.idem]
      rw [heq]
      calc ‖((1 - P) * Q) (Q x)‖ ≤ ‖(1 - P) * Q‖ * ‖Q x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * ‖Q x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hsq : ‖(P - Q) x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [h1 x]
      have hpyth := hQ.pythagoras x
      have hA2 : ‖(P * (1 - Q)) x‖ ^ 2 ≤ (M * ‖(1 - Q) x‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((P * (1 - Q)) x), mul_nonneg hM0 (norm_nonneg ((1 - Q) x))]) hA
      have hB2 : ‖((1 - P) * Q) x‖ ^ 2 ≤ (M * ‖Q x‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (((1 - P) * Q) x), mul_nonneg hM0 (norm_nonneg (Q x))]) hB
      calc ‖(P * (1 - Q)) x‖ ^ 2 + ‖((1 - P) * Q) x‖ ^ 2
          ≤ M ^ 2 * ‖(1 - Q) x‖ ^ 2 + M ^ 2 * ‖Q x‖ ^ 2 := by linarith
        _ = M ^ 2 * (‖Q x‖ ^ 2 + ‖(1 - Q) x‖ ^ 2) := by ring
        _ = M ^ 2 * ‖x‖ ^ 2 := by rw [hpyth]
        _ = (M * ‖x‖) ^ 2 := by ring
    nlinarith [norm_nonneg ((P - Q) x), mul_nonneg hM0 (norm_nonneg x)]
  · apply max_le
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have hle : ‖(P * (1 - Q)) x‖ ≤ ‖(P - Q) x‖ := by
        have hsq : ‖(P * (1 - Q)) x‖ ^ 2 ≤ ‖(P - Q) x‖ ^ 2 := by
          rw [h1 x]; linarith [sq_nonneg ‖((1 - P) * Q) x‖]
        nlinarith [norm_nonneg ((P * (1 - Q)) x), norm_nonneg ((P - Q) x)]
      exact le_trans hle (ContinuousLinearMap.le_opNorm (P - Q) x)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      have hle : ‖((1 - P) * Q) x‖ ≤ ‖(P - Q) x‖ := by
        have hsq : ‖((1 - P) * Q) x‖ ^ 2 ≤ ‖(P - Q) x‖ ^ 2 := by
          rw [h1 x]; linarith [sq_nonneg ‖(P * (1 - Q)) x‖]
        nlinarith [norm_nonneg (((1 - P) * Q) x), norm_nonneg ((P - Q) x)]
      exact le_trans hle (ContinuousLinearMap.le_opNorm (P - Q) x)

lemma IsOrthoProj.norm_sub_le_one {P Q : H →L[ℂ] H} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    ‖P - Q‖ ≤ 1 := by
  rw [norm_sub_proj_eq_max hP hQ]
  apply max_le
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    calc ‖(P * (1 - Q)) x‖ = ‖P ((1 - Q) x)‖ := rfl
      _ ≤ ‖(1 - Q) x‖ := hP.norm_le_one _
      _ ≤ ‖x‖ := hQ.one_sub.norm_le_one _
      _ = 1 * ‖x‖ := (one_mul _).symm
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    calc ‖((1 - P) * Q) x‖ = ‖(1 - P) (Q x)‖ := rfl
      _ ≤ ‖Q x‖ := hP.one_sub.norm_le_one _
      _ ≤ ‖x‖ := hQ.norm_le_one _
      _ = 1 * ‖x‖ := (one_mul _).symm

/-- Exact algebraic `sin 2Θ` identity for any two orthogonal projections `P, Q`:
`(P Q (1 - P)) (P Q (1 - P))^* = T - T^2` where `T = P (1 - Q) P`. -/
theorem sin_two_theta_algebra {P Q : H →L[ℂ] H} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    let X := P * Q * (1 - P)
    let T := P * (1 - Q) * P
    X * ContinuousLinearMap.adjoint X = T - T * T := by
  intro X T
  have hadjX : ContinuousLinearMap.adjoint X = (1 - P) * Q * P := by
    have hcomp : X = (P.comp Q).comp (1 - P) := rfl
    rw [hcomp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      hP.selfAdj, hQ.selfAdj, hP.one_sub.selfAdj]
    rfl
  rw [hadjX]
  have h1 : X * ((1 - P) * Q * P) = P * Q * P - P * Q * P * Q * P := by
    simp only [X]
    calc P * Q * (1 - P) * ((1 - P) * Q * P)
        = P * Q * ((1 - P) * (1 - P)) * Q * P := by simp only [mul_assoc]
      _ = P * Q * (1 - P) * Q * P := by rw [hP.one_sub.idem]
      _ = P * Q * Q * P - P * Q * P * Q * P := by
          rw [mul_sub, mul_one, sub_mul, sub_mul]
      _ = P * Q * P - P * Q * P * Q * P := by
          rw [show P * Q * Q = P * (Q * Q) by rw [mul_assoc], hQ.idem]
  have hT : T = P - P * Q * P := by
    simp only [T, mul_sub, mul_one, sub_mul, hP.idem]
  have hT2 : T * T = P - P * Q * P - P * Q * P + P * Q * P * Q * P := by
    rw [hT, mul_sub, sub_mul, sub_mul, hP.idem]
    have hPQP : P * (P * Q * P) = P * Q * P := by
      rw [← mul_assoc, ← mul_assoc, hP.idem]
    have hPQPP : P * Q * P * P = P * Q * P := by
      rw [mul_assoc (P * Q), hP.idem]
    have hPQPPQP : P * Q * P * (P * Q * P) = P * Q * P * Q * P := by
      calc P * Q * P * (P * Q * P) = P * Q * (P * P) * Q * P := by simp only [mul_assoc]
        _ = P * Q * P * Q * P := by rw [hP.idem]
    rw [hPQP, hPQPP, hPQPPQP]
    abel
  rw [h1, hT2, hT]
  abel

/-- One-sided helper for the geodesic angle triangle inequality on orthogonal projections. -/
lemma proj_one_side_angle_triangle {A B C : H →L[ℂ] H}
    (hA : IsOrthoProj A) (hB : IsOrthoProj B) (hC : IsOrthoProj C)
    (hAB_BC : Real.arcsin ‖A - B‖ + Real.arcsin ‖B - C‖ ≤ π / 2) :
    ‖(1 - A) * C‖ ≤ Real.sin (Real.arcsin ‖A - B‖ + Real.arcsin ‖B - C‖) := by
  set α : ℝ := Real.arcsin ‖A - B‖
  set β : ℝ := Real.arcsin ‖B - C‖
  have hα0 : 0 ≤ α := Real.arcsin_nonneg.mpr (norm_nonneg _)
  have hβ0 : 0 ≤ β := Real.arcsin_nonneg.mpr (norm_nonneg _)
  have hAB1 : ‖A - B‖ ≤ 1 := hA.norm_sub_le_one hB
  have hBC1 : ‖B - C‖ ≤ 1 := hB.norm_sub_le_one hC
  have hsinα : Real.sin α = ‖A - B‖ := Real.sin_arcsin (by linarith [norm_nonneg (A - B)]) hAB1
  have hsinβ : Real.sin β = ‖B - C‖ := Real.sin_arcsin (by linarith [norm_nonneg (B - C)]) hBC1
  have hsin_nn : 0 ≤ Real.sin (α + β) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  apply ContinuousLinearMap.opNorm_le_bound _ hsin_nn
  intro x
  by_cases hCx : C x = 0
  · change ‖(1 - A) (C x)‖ ≤ Real.sin (α + β) * ‖x‖
    rw [hCx, map_zero, norm_zero]
    exact mul_nonneg hsin_nn (norm_nonneg x)
  · set r : ℝ := ‖C x‖
    have hr : 0 < r := norm_pos_iff.mpr hCx
    have hr_le : r ≤ ‖x‖ := hC.norm_le_one x
    set v : H := (r⁻¹ : ℂ) • C x
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact inv_mul_cancel₀ (ne_of_gt hr)
    have hCv : C v = v := by
      simp only [v, map_smul]; congr 1
      change (C * C) x = C x; rw [hC.idem]
    suffices hv_le : ‖(1 - A) v‖ ≤ Real.sin (α + β) by
      change ‖(1 - A) (C x)‖ ≤ Real.sin (α + β) * ‖x‖
      have hscale : (1 - A) (C x) = (r : ℂ) • (1 - A) v := by
        simp only [v, map_smul, smul_smul]
        have : (r : ℂ) * (r⁻¹ : ℂ) = 1 := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hr),
            Complex.ofReal_one]
        rw [this, one_smul]
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      calc r * ‖(1 - A) v‖ ≤ r * Real.sin (α + β) := mul_le_mul_of_nonneg_left hv_le (le_of_lt hr)
        _ ≤ ‖x‖ * Real.sin (α + β) := mul_le_mul_of_nonneg_right hr_le hsin_nn
        _ = Real.sin (α + β) * ‖x‖ := mul_comm _ _
    by_cases hBv : B v = 0
    · have h1Bv : ‖(1 - B) v‖ = 1 := by
        have h := hB.pythagoras v
        rw [hBv, norm_zero, hv_norm] at h
        nlinarith [norm_nonneg ((1 - B) v)]
      have hBC_ge : 1 ≤ ‖B - C‖ := by
        rw [norm_sub_proj_eq_max hB hC]
        apply le_trans _ (le_max_right _ _)
        have h2 : ((1 - B) * C) v = (1 - B) v := by change (1 - B) (C v) = (1 - B) v; rw [hCv]
        have h3 := ContinuousLinearMap.le_opNorm ((1 - B) * C) v
        rw [h2, h1Bv, hv_norm, mul_one] at h3
        exact h3
      have hBC_eq : ‖B - C‖ = 1 := le_antisymm hBC1 hBC_ge
      have hβ_eq : β = π / 2 := by simp only [β, hBC_eq, Real.arcsin_one]
      have hα_eq : α = 0 := by linarith
      rw [hα_eq, hβ_eq, zero_add, Real.sin_pi_div_two]
      calc ‖(1 - A) v‖ ≤ ‖v‖ := hA.one_sub.norm_le_one v
        _ = 1 := hv_norm
    · set r₁ : ℝ := ‖B v‖
      have hr₁ : 0 < r₁ := norm_pos_iff.mpr hBv
      set w₁ : H := (r₁⁻¹ : ℂ) • B v
      have hw₁_norm : ‖w₁‖ = 1 := by
        simp only [w₁, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₁]
        exact inv_mul_cancel₀ (ne_of_gt hr₁)
      have hBw₁ : B w₁ = w₁ := by
        simp only [w₁, map_smul]; congr 1
        change (B * B) v = B v; rw [hB.idem]
      have hdS_vw₁ : dS v w₁ ≤ β := by
        have hre : RCLike.re ⟪v, w₁⟫_ℂ = r₁ := by
          have h1 : ⟪v, B v⟫_ℂ = ((‖B v‖ ^ 2 : ℝ) : ℂ) := by
            have hBsq : B v = B (B v) := by change B v = (B * B) v; rw [hB.idem]
            calc ⟪v, B v⟫_ℂ = ⟪v, (ContinuousLinearMap.adjoint B) (B v)⟫_ℂ := by
                  rw [hB.selfAdj, ← hBsq]
              _ = ⟪B v, B v⟫_ℂ := ContinuousLinearMap.adjoint_inner_right B v (B v)
              _ = (‖B v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (B v)
              _ = ((‖B v‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ 2).symm
          simp only [w₁, inner_smul_right, h1]
          have : RCLike.re ((r₁⁻¹ : ℂ) * ((r₁ ^ 2 : ℝ) : ℂ)) = r₁⁻¹ * r₁ ^ 2 := by
            rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; rfl
          rw [this]
          field_simp [ne_of_gt hr₁]
        have hcos_ge : Real.cos β ≤ RCLike.re ⟪v, w₁⟫_ℂ := by
          rw [hre]
          have hpyth := hB.pythagoras v
          rw [hv_norm] at hpyth
          have h1Bv_le : ‖(1 - B) v‖ ≤ Real.sin β := by
            rw [hsinβ, norm_sub_proj_eq_max hB hC]
            have h2 : ((1 - B) * C) v = (1 - B) v := by
              change (1 - B) (C v) = (1 - B) v; rw [hCv]
            calc ‖(1 - B) v‖ = ‖((1 - B) * C) v‖ := by rw [h2]
              _ ≤ ‖(1 - B) * C‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
              _ = ‖(1 - B) * C‖ := by rw [hv_norm, mul_one]
              _ ≤ max ‖B * (1 - C)‖ ‖(1 - B) * C‖ := le_max_right _ _
          have hcosβ_nn : 0 ≤ Real.cos β :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
          have hsq : Real.cos β ^ 2 ≤ r₁ ^ 2 := by
            have hcs := Real.sin_sq_add_cos_sq β
            have h1s : ‖(1 - B) v‖ ^ 2 ≤ Real.sin β ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg ((1 - B) v), Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [Real.pi_pos])]) h1Bv_le
            nlinarith
          nlinarith
        unfold dS
        calc Real.arccos (RCLike.re ⟪v, w₁⟫_ℂ) ≤ Real.arccos (Real.cos β) :=
              Real.arccos_le_arccos hcos_ge
          _ = β := Real.arccos_cos hβ0 (by linarith [Real.pi_pos])
      by_cases hAw₁ : A w₁ = 0
      · have h1Aw₁ : ‖(1 - A) w₁‖ = 1 := by
          have h := hA.pythagoras w₁
          rw [hAw₁, norm_zero, hw₁_norm] at h
          nlinarith [norm_nonneg ((1 - A) w₁)]
        have hAB_ge : 1 ≤ ‖A - B‖ := by
          rw [norm_sub_proj_eq_max hA hB]
          apply le_trans _ (le_max_right _ _)
          have h2 : ((1 - A) * B) w₁ = (1 - A) w₁ := by
            change (1 - A) (B w₁) = (1 - A) w₁; rw [hBw₁]
          have h3 := ContinuousLinearMap.le_opNorm ((1 - A) * B) w₁
          rw [h2, h1Aw₁, hw₁_norm, mul_one] at h3
          exact h3
        have hAB_eq : ‖A - B‖ = 1 := le_antisymm hAB1 hAB_ge
        have hα_eq : α = π / 2 := by simp only [α, hAB_eq, Real.arcsin_one]
        have hβ_eq : β = 0 := by linarith
        rw [hα_eq, hβ_eq, add_zero, Real.sin_pi_div_two]
        calc ‖(1 - A) v‖ ≤ ‖v‖ := hA.one_sub.norm_le_one v
          _ = 1 := hv_norm
      · set r₀ : ℝ := ‖A w₁‖
        have hr₀ : 0 < r₀ := norm_pos_iff.mpr hAw₁
        set w₀ : H := (r₀⁻¹ : ℂ) • A w₁
        have hw₀_norm : ‖w₀‖ = 1 := by
          simp only [w₀, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀]
          exact inv_mul_cancel₀ (ne_of_gt hr₀)
        have hAw₀ : A w₀ = w₀ := by
          simp only [w₀, map_smul]; congr 1
          change (A * A) w₁ = A w₁; rw [hA.idem]
        have hdS_w₁w₀ : dS w₁ w₀ ≤ α := by
          have hre : RCLike.re ⟪w₁, w₀⟫_ℂ = r₀ := by
            have h1 : ⟪w₁, A w₁⟫_ℂ = ((‖A w₁‖ ^ 2 : ℝ) : ℂ) := by
              have hAsq : A w₁ = A (A w₁) := by change A w₁ = (A * A) w₁; rw [hA.idem]
              calc ⟪w₁, A w₁⟫_ℂ = ⟪w₁, (ContinuousLinearMap.adjoint A) (A w₁)⟫_ℂ := by
                    rw [hA.selfAdj, ← hAsq]
                _ = ⟪A w₁, A w₁⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A w₁ (A w₁)
                _ = (‖A w₁‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (A w₁)
                _ = ((‖A w₁‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ 2).symm
            simp only [w₀, inner_smul_right, h1]
            have : RCLike.re ((r₀⁻¹ : ℂ) * ((r₀ ^ 2 : ℝ) : ℂ)) = r₀⁻¹ * r₀ ^ 2 := by
              rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; rfl
            rw [this]
            field_simp [ne_of_gt hr₀]
          have hcos_ge : Real.cos α ≤ RCLike.re ⟪w₁, w₀⟫_ℂ := by
            rw [hre]
            have hpyth := hA.pythagoras w₁
            rw [hw₁_norm] at hpyth
            have h1Aw₁_le : ‖(1 - A) w₁‖ ≤ Real.sin α := by
              rw [hsinα, norm_sub_proj_eq_max hA hB]
              have h2 : ((1 - A) * B) w₁ = (1 - A) w₁ := by
                change (1 - A) (B w₁) = (1 - A) w₁; rw [hBw₁]
              calc ‖(1 - A) w₁‖ = ‖((1 - A) * B) w₁‖ := by rw [h2]
                _ ≤ ‖(1 - A) * B‖ * ‖w₁‖ := ContinuousLinearMap.le_opNorm _ _
                _ = ‖(1 - A) * B‖ := by rw [hw₁_norm, mul_one]
                _ ≤ max ‖A * (1 - B)‖ ‖(1 - A) * B‖ := le_max_right _ _
            have hcosα_nn : 0 ≤ Real.cos α :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
            have hsq : Real.cos α ^ 2 ≤ r₀ ^ 2 := by
              have hcs := Real.sin_sq_add_cos_sq α
              have h1s : ‖(1 - A) w₁‖ ^ 2 ≤ Real.sin α ^ 2 :=
                sq_le_sq' (by linarith [norm_nonneg ((1 - A) w₁), Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith [Real.pi_pos])]) h1Aw₁_le
              nlinarith
            nlinarith
          unfold dS
          calc Real.arccos (RCLike.re ⟪w₁, w₀⟫_ℂ) ≤ Real.arccos (Real.cos α) :=
                Real.arccos_le_arccos hcos_ge
            _ = α := Real.arccos_cos hα0 (by linarith [Real.pi_pos])
        have hdS_vw₀ : dS v w₀ ≤ α + β := by
          have htri := dS_triangle hv_norm hw₁_norm hw₀_norm
          linarith
        have hAv_ge : Real.cos (α + β) ≤ ‖A v‖ := by
          have hcos_le : Real.cos (α + β) ≤ RCLike.re ⟪v, w₀⟫_ℂ := by
            rw [← cos_dS hv_norm hw₀_norm]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (dS_nonneg v w₀) (by linarith [Real.pi_pos]) hdS_vw₀
          have hre_le_Av : RCLike.re ⟪v, w₀⟫_ℂ ≤ ‖A v‖ := by
            have h1 : ⟪v, w₀⟫_ℂ = ⟪A v, w₀⟫_ℂ := by
              calc ⟪v, w₀⟫_ℂ = ⟪v, A w₀⟫_ℂ := by rw [hAw₀]
                _ = ⟪v, (ContinuousLinearMap.adjoint A) w₀⟫_ℂ := by rw [hA.selfAdj]
                _ = ⟪A v, w₀⟫_ℂ := ContinuousLinearMap.adjoint_inner_right A v w₀
            rw [h1]
            calc RCLike.re ⟪A v, w₀⟫_ℂ ≤ ‖⟪A v, w₀⟫_ℂ‖ := Complex.re_le_norm _
              _ ≤ ‖A v‖ * ‖w₀‖ := norm_inner_le_norm _ _
              _ = ‖A v‖ := by rw [hw₀_norm, mul_one]
          exact le_trans hcos_le hre_le_Av
        have hcos_nn : 0 ≤ Real.cos (α + β) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hAB_BC⟩
        have hpyth := hA.pythagoras v
        rw [hv_norm] at hpyth
        have hcs := Real.sin_sq_add_cos_sq (α + β)
        have hsq_Av : Real.cos (α + β) ^ 2 ≤ ‖A v‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (A v)]) hAv_ge
        have hsq : ‖(1 - A) v‖ ^ 2 ≤ Real.sin (α + β) ^ 2 := by nlinarith
        nlinarith [norm_nonneg ((1 - A) v)]

/-- Geodesic angle triangle inequality on orthogonal projections:
if `arcsin ‖P₀ - P₁‖ + arcsin ‖P₁ - P₂‖ ≤ π / 2`, then
`arcsin ‖P₀ - P₂‖ ≤ arcsin ‖P₀ - P₁‖ + arcsin ‖P₁ - P₂‖`. -/
theorem proj_angle_triangle {P₀ P₁ P₂ : H →L[ℂ] H}
    (h0 : IsOrthoProj P₀) (h1 : IsOrthoProj P₁) (h2 : IsOrthoProj P₂)
    (hsum : Real.arcsin ‖P₀ - P₁‖ + Real.arcsin ‖P₁ - P₂‖ ≤ π / 2) :
    Real.arcsin ‖P₀ - P₂‖ ≤ Real.arcsin ‖P₀ - P₁‖ + Real.arcsin ‖P₁ - P₂‖ := by
  set θ₁ : ℝ := Real.arcsin ‖P₀ - P₁‖
  set θ₂ : ℝ := Real.arcsin ‖P₁ - P₂‖
  have hθ₁_nn : 0 ≤ θ₁ := Real.arcsin_nonneg.mpr (norm_nonneg _)
  have hθ₂_nn : 0 ≤ θ₂ := Real.arcsin_nonneg.mpr (norm_nonneg _)
  suffices hle : ‖P₀ - P₂‖ ≤ Real.sin (θ₁ + θ₂) by
    calc Real.arcsin ‖P₀ - P₂‖ ≤ Real.arcsin (Real.sin (θ₁ + θ₂)) := Real.arcsin_le_arcsin hle
      _ = θ₁ + θ₂ := Real.arcsin_sin (by linarith) hsum
  rw [norm_sub_proj_eq_max h0 h2]
  apply max_le
  · have hsub1 : (1 - P₀) - (1 - P₁) = -(P₀ - P₁) := by abel
    have hsub2 : (1 - P₁) - (1 - P₂) = -(P₁ - P₂) := by abel
    have hn1 : ‖(1 - P₀) - (1 - P₁)‖ = ‖P₀ - P₁‖ := by rw [hsub1, norm_neg]
    have hn2 : ‖(1 - P₁) - (1 - P₂)‖ = ‖P₁ - P₂‖ := by rw [hsub2, norm_neg]
    have hres := proj_one_side_angle_triangle h0.one_sub h1.one_sub h2.one_sub (by rwa [hn1, hn2])
    rw [hn1, hn2, sub_sub_cancel] at hres
    exact hres
  · exact proj_one_side_angle_triangle h0 h1 h2 hsum

end Projections

end NonlinearBohrFavard

end
