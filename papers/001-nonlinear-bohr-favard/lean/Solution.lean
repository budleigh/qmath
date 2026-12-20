module

public import NonlinearBohrFavard

@[expose] public section

/-!
# Solution: Sharp Nonlinear Bohr–Favard Inequality and Spectral Subspace Perturbation

This module restates the Mathlib-only definitions from `Challenge.lean` verbatim
and bridges every advertised theorem directly to its sorry-free proof in the
`NonlinearBohrFavard` library.
-/

noncomputable section

open Real Complex MeasureTheory Set InnerProductSpace
open scoped Real InnerProductSpace Classical

namespace NonlinearBohrFavardChallenge

/-! ### Definitions (verbatim match to `Challenge.lean`) -/

/-- Inverse Fourier transform `η̌(t) = (2π)⁻¹ ∫ η(ξ) e^{i t ξ} dξ` of a test function `η : ℝ → ℂ`. -/
def invFourier (η : ℝ → ℂ) (t : ℝ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ ξ : ℝ, η ξ * Complex.exp (I * (t : ℂ) * (ξ : ℂ))

/-- Distributional high-pass Fourier support `supp(φ̂) ⊂ (-∞, -1] ∪ [1, ∞)`:
pairing `φ` against the inverse Fourier transform of every `C_c^∞(-1, 1)` test function
vanishes identically. -/
def HasHighPassFourierSupport (φ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) η → tsupport η ⊆ Ioo (-1 : ℝ) 1 →
    ∫ t : ℝ, invFourier η t * (φ t : ℂ) = 0

/-- The sharp extremal sine-triangle wave `φ_c⋆(t) = sin(c arcsin(cos t))`. -/
def phiStar (c t : ℝ) : ℝ := Real.sin (c * Real.arcsin (Real.cos t))

/-- Spherical geodesic distance `d_S(x, y) = arccos(Re ⟪x, y⟫_ℂ)` on a complex inner product space. -/
def dS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) : ℝ :=
  Real.arccos (RCLike.re ⟪x, y⟫_ℂ)

/-- An orthogonal projection `P : H →L[ℂ] H` satisfies `P * P = P` and `P† = P`. -/
def IsOrthoProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) : Prop :=
  P * P = P ∧ ContinuousLinearMap.adjoint P = P

/-- Self-adjointness of a bounded linear operator `A : H →L[ℂ] H`. -/
def IsSelfAdjointCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.adjoint A = A

/-- A self-adjoint bounded linear operator is symmetric as a linear map. -/
lemma IsSelfAdjointCLM.isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    A.toLinearMap.IsSymmetric := fun x y => by
  have h : ⟪x, A y⟫_ℂ = ⟪A x, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right A x y, hA]
  exact h.symm

/-- Orthonormal eigenbasis of a self-adjoint operator `A` on finite-dimensional `H`. -/
def eigBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H :=
  hA.isSymmetric.eigenvectorBasis rfl

/-- Real eigenvalues of a self-adjoint operator `A` on finite-dimensional `H`. -/
def eigVal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    Fin (Module.finrank ℂ H) → ℝ :=
  hA.isSymmetric.eigenvalues rfl

/-- Spectral projection `E_A(S)` onto the eigenspaces with eigenvalue in `S : Set ℝ`. -/
def spectralProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) (S : Set ℝ) : H →L[ℂ] H :=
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

/-- Open `r`-neighborhood `O_r(S) = {x ∈ ℝ : ∃ s ∈ S, |x - s| < r}` of a set `S ⊆ ℝ`. -/
def openNbhd (S : Set ℝ) (r : ℝ) : Set ℝ := {x : ℝ | ∃ s ∈ S, |x - s| < r}

/-! ### Part 1: Theorem 1.1 (Full Generality over `ℝ`) -/

theorem spherical_speed_iff_arcsin_lipschitz {c : ℝ} (hc0 : 0 < c) {φ : ℝ → ℝ}
    (hbdd : ∀ t : ℝ, |φ t| ≤ 1) :
    ((∃ K : NNReal, LipschitzWith K φ) ∧
      ∀ᵐ t ∂volume, φ t ^ 2 + (deriv φ t / c) ^ 2 ≤ 1) ↔
    LipschitzWith (Real.toNNReal c) (Real.arcsin ∘ φ) :=
  NonlinearBohrFavard.spherical_speed_iff_arcsin_lipschitz hc0 hbdd

theorem nonlinear_bohr_favard_fourier {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {φ : ℝ → ℝ} (hbdd : ∀ t : ℝ, |φ t| ≤ 1)
    (harc : LipschitzWith (Real.toNNReal c) (Real.arcsin ∘ φ))
    (hsupp : HasHighPassFourierSupport φ) (t₀ : ℝ) :
    |φ t₀| ≤ Real.sin (π * c / 2) :=
  NonlinearBohrFavard.nonlinear_bohr_favard_fourier hc0 hc1 hbdd harc hsupp t₀

theorem nonlinear_bohr_favard_sharp_fourier {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    phiStar c 0 = Real.sin (π * c / 2) ∧
    LipschitzWith (Real.toNNReal c) (phiStar c) ∧
    (∀ t : ℝ, |phiStar c t| ≤ 1) ∧
    (∀ᵐ t ∂volume, phiStar c t ^ 2 + (deriv (phiStar c) t / c) ^ 2 = 1) ∧
    HasHighPassFourierSupport (phiStar c) := by
  obtain ⟨h0, hlip, hbdd, hspd, _⟩ := NonlinearBohrFavard.nonlinear_bohr_favard_sharp hc0 hc1
  exact ⟨h0, hlip, hbdd, hspd, NonlinearBohrFavard.phiStar_fourier_support c⟩

/-! ### Part 2: Arbitrary Complex Hilbert-Space Geometry (Lemmas 4.1(i) & 4.3) -/

theorem dS_triangle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    dS x z ≤ dS x y + dS y z :=
  NonlinearBohrFavard.dS_triangle hx hy hz

theorem norm_sub_proj_eq_max {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : H →L[ℂ] H} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    ‖P - Q‖ = max ‖P * (1 - Q)‖ ‖(1 - P) * Q‖ :=
  NonlinearBohrFavard.norm_sub_proj_eq_max ⟨hP.1, hP.2⟩ ⟨hQ.1, hQ.2⟩

theorem sin_two_theta_algebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : H →L[ℂ] H} (hP : IsOrthoProj P) (hQ : IsOrthoProj Q) :
    let X := P * Q * (1 - P)
    let T := P * (1 - Q) * P
    X * ContinuousLinearMap.adjoint X = T - T * T :=
  NonlinearBohrFavard.sin_two_theta_algebra ⟨hP.1, hP.2⟩ ⟨hQ.1, hQ.2⟩

theorem proj_angle_triangle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P₀ P₁ P₂ : H →L[ℂ] H}
    (h0 : IsOrthoProj P₀) (h1 : IsOrthoProj P₁) (h2 : IsOrthoProj P₂)
    (hsum : Real.arcsin ‖P₀ - P₁‖ + Real.arcsin ‖P₁ - P₂‖ ≤ π / 2) :
    Real.arcsin ‖P₀ - P₂‖ ≤ Real.arcsin ‖P₀ - P₁‖ + Real.arcsin ‖P₁ - P₂‖ :=
  NonlinearBohrFavard.proj_angle_triangle ⟨h0.1, h0.2⟩ ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩ hsum

/-! ### Part 3: Operator Perturbation Bounds (Finite-Dimensional Complex Hilbert Spaces) -/

private lemma eigVal_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A) :
    eigVal hA = NonlinearBohrFavard.eigVal hA := rfl

private lemma spectralProj_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjointCLM A)
    (S : Set ℝ) :
    spectralProj hA S = NonlinearBohrFavard.spectralProj hA S := by
  ext x
  rfl

theorem sharp_nonlinear_bdm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] {A H_op : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hH : IsSelfAdjointCLM H_op)
    {E₁ E₂ : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ lam ∈ E₁, ∀ μ ∈ E₂, δ ≤ |lam - μ|)
    (hV_le : ‖H_op - A‖ ≤ δ) :
    ‖spectralProj hA E₁ * spectralProj hH E₂‖ ≤ Real.sin (π / 2 * (‖H_op - A‖ / δ)) := by
  rw [spectralProj_eq, spectralProj_eq]
  exact NonlinearBohrFavard.sharp_nonlinear_bdm hA hH hδ hsep hV_le

theorem sharp_nonlinear_sin2theta {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] {A V Q : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j|)
    (hV_le : ‖V‖ ≤ d / 2)
    (hQ : IsOrthoProj Q) (hcomm : Q * (A + V) = (A + V) * Q) :
    2 * ‖spectralProj hA σ * Q * (1 - spectralProj hA σ)‖ ≤ Real.sin (π * (‖V‖ / d)) := by
  rw [spectralProj_eq]
  exact NonlinearBohrFavard.sharp_nonlinear_sin2theta hA hV hd hgap hV_le ⟨hQ.1, hQ.2⟩ hcomm

theorem sharp_sp01_resolution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ σ, ∀ j, eigVal hA j ∉ σ → d ≤ |s - eigVal hA j|)
    (hV_lt : ‖V‖ < d / 2) :
    let hAV : IsSelfAdjointCLM (A + V) := by
      unfold IsSelfAdjointCLM at *; rw [map_add, hA, hV]
    let Q := spectralProj hAV (openNbhd σ (d / 2))
    ‖spectralProj hA σ - Q‖ ≤ Real.sin (π / 2 * (‖V‖ / d)) ∧
    ‖spectralProj hA σ - Q‖ < 1 / Real.sqrt 2 := by
  dsimp only
  rw [spectralProj_eq, spectralProj_eq]
  exact NonlinearBohrFavard.sharp_sp01_resolution hA hV hd hgap hV_lt

theorem off_diagonal_spectral_localization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [CompleteSpace H] {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ i j, eigVal hA i ∈ σ → eigVal hA j ∉ σ → d ≤ |eigVal hA i - eigVal hA j|)
    (hoff1 : spectralProj hA σ * V * spectralProj hA σ = 0)
    (hoff2 : (1 - spectralProj hA σ) * V * (1 - spectralProj hA σ) = 0)
    (j : Fin (Module.finrank ℂ H)) :
    let hAV : IsSelfAdjointCLM (A + V) := by
      unfold IsSelfAdjointCLM at *; rw [map_add, hA, hV]
    ∃ i : Fin (Module.finrank ℂ H),
      |eigVal hAV j - eigVal hA i| ≤ (Real.sqrt (d ^ 2 + 4 * ‖V‖ ^ 2) - d) / 2 := by
  dsimp only
  rw [spectralProj_eq] at hoff1 hoff2
  exact NonlinearBohrFavard.off_diagonal_spectral_localization hA hV hd hgap hoff1 hoff2 j

theorem off_diagonal_threshold {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [CompleteSpace H] {A V : H →L[ℂ] H}
    (hA : IsSelfAdjointCLM A) (hV : IsSelfAdjointCLM V)
    {σ : Set ℝ} {d : ℝ} (hd : 0 < d)
    (hgap : ∀ s ∈ σ, ∀ j, eigVal hA j ∉ σ → d ≤ |s - eigVal hA j|)
    (hoff1 : spectralProj hA σ * V * spectralProj hA σ = 0)
    (hoff2 : (1 - spectralProj hA σ) * V * (1 - spectralProj hA σ) = 0)
    (hV_lt : ‖V‖ < (3 - Real.sqrt 2) / 2 * d) :
    let hAV : IsSelfAdjointCLM (A + V) := by
      unfold IsSelfAdjointCLM at *; rw [map_add, hA, hV]
    let P := spectralProj hA σ
    let Q := spectralProj hAV (openNbhd σ (d / 2))
    ‖P - Q‖ < 1 ∧
    Real.arcsin ‖P - Q‖ ≤
      if ‖V‖ ≤ d / 2 then π / 2 * (‖V‖ / d)
      else π / 4 + π / 2 * ((‖V‖ - d / 2) / ((2 - Real.sqrt 2) * d)) := by
  dsimp only
  rw [spectralProj_eq] at hoff1 hoff2 ⊢
  rw [spectralProj_eq]
  exact NonlinearBohrFavard.off_diagonal_threshold hA hV hd hgap hoff1 hoff2 hV_lt

end NonlinearBohrFavardChallenge
