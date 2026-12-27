module

public import Proofs.Certificate
public import Proofs.Finish
public import Proofs.Formulas
public import Proofs.RampBuild
public import Proofs.Speed
public import Proofs.Metric
public import Proofs.Sharp
public import Proofs.Optimal
public import Proofs.Strategy

@[expose] public section

noncomputable section
namespace TwoServer

theorem endCondition : TerminalBound := finish Poly.certified

theorem driftBound : OrderedSub := ordered_from_ramp (buildRamp endCondition)

theorem speedFloor (w : Work) (hw : ∀ i, 0 < w i) (P : Potential w) :
    1 - 1 / Real.exp 1 ≤ P.speed :=
  speed_lower driftBound w hw P

theorem starUpper (w : Work) (hw : ∀ i, 0 ≤ w i) (i : Site) :
    ∃ B, Online.Feasible w (Real.exp 1 / (Real.exp 1 - 1)) i B := by
  apply fromSpeed _ w hw i
  intro v hv
  obtain ⟨P⟩ := existsPotential v hv
  exact ⟨P, speedFloor v hv P⟩

/-- The Bein–Iwama–Kawahara conjecture, for each starting pair and all
finite request sequences against every labeled offline schedule. -/
theorem threePoint (δ : Site → Site → ℝ) (metric : Metric3 δ) (i : Site) :
    Competitive δ (Real.exp 1 / (Real.exp 1 - 1)) i :=
  metric_of_star starUpper δ metric i

open Filter Topology

private theorem half_floor : (1 : ℝ) / 2 ≤ 1 - 1 / Real.exp 1 := by
  have he : 2 ≤ Real.exp 1 := by linarith [exp_bracket.1]
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) he
  linarith

/-- For each positive star, the reciprocal drift is the minimum over
nonnegative competitive ratios. No separate speed hypothesis is required. -/
theorem leastRatio {w : Work} (hw : ∀ j, 0 < w j) (P : Potential w) (i : Site) :
    IsLeast {R : ℝ | 0 ≤ R ∧ Competitive (Online.d w) R i} (1 / P.speed) := by
  have hs : 0 < P.speed :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (half_floor.trans (speedFloor w hw P))
  constructor
  · have hR : 0 ≤ 1 / P.speed := (one_div_pos.mpr hs).le
    exact ⟨hR, (competitive_iff_speed hw P hR i).mpr ((div_le_iff₀ hs).mp le_rfl)⟩
  · intro R hR
    exact (div_le_iff₀ hs).mpr ((competitive_iff_speed hw P hR.1 i).mp hR.2)

/-- The labels and positive denominators are chosen before the initial
hole. The interval estimates and the travel guarantee use the same plan. -/
theorem numericalStrategy
    (δ : Site → Site → ℝ) (hd : Metric3 δ) (sep : ∀ i j, i ≠ j → 0 < δ i j) :
    ∃ (w : Work) (s : Labels), (∀ j, 0 ≤ w j) ∧ δ = Online.d w ∧
      w s.c ≤ w s.a ∧ 0 < w s.a ∧ w s.a ≤ w s.b ∧ Tendsto (s.radius w) atTop (𝓝 0) ∧
      ∀ i, ∃ (p : Online.Plan) (B : ℝ), Online.Valid p i ∧ s.Certifies w i p ∧
        Legal (Online.kernel p) ∧ 0 ≤ B ∧
        ∀ x y, PairAt i x y → ∀ t : Schedule, Covers t →
          expectedTravel (Online.kernel p) δ [] i (t.map Prod.fst) ≤
            (Real.exp 1 / (Real.exp 1 - 1)) * travel δ x y t + B := by
  let v := 1 - 1 / Real.exp 1
  have hv : 1 / 2 ≤ v := half_floor
  have heq : Real.exp 1 / (Real.exp 1 - 1) = 1 / v := by
    have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hp := Real.exp_pos 1
    have he1 := sub_pos.mpr he
    unfold v
    field_simp
  rw [heq]
  have speed (u : Work) (hu : ∀ j, 0 < u j) : ∃ P : Potential u, v ≤ P.speed := by
    obtain ⟨P⟩ := existsPotential u hu
    exact ⟨P, speedFloor u hu P⟩
  obtain ⟨w, hw, he⟩ := hd.star
  obtain ⟨s, hc, ha, hab⟩ := sorted_labels (w := w) (by rwa [← he])
  refine ⟨w, s, hw, he, hc, ha, hab, s.radius_zero ha (ha.trans_le hab) (hw s.c), ?_⟩
  intro i
  obtain ⟨p, hp, bound, cert⟩ := s.certified_plan hv speed w hw ha hab i
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hw j)
  exact ⟨p, _, hp, cert, hp.legal, add_nonneg (div_nonneg
    (mul_nonneg (by norm_num) hs) hv'.le) hs, hp.travel_bound hd he (one_div_pos.mpr hv').le bound⟩

end TwoServer
