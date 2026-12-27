module

public import Proofs.Certificate
public import Proofs.Finish
public import Proofs.Formulas
public import Proofs.RampBuild
public import Proofs.Speed
public import Proofs.Metric
public import Proofs.Sharp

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

end TwoServer
