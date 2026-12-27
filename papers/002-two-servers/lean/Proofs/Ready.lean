module

public import Proofs.Work
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Comparing a potential with a subsolution only requires states reached by
at least one request. No continuity assumption is imposed on the subsolution. -/

noncomputable section
namespace TwoServer

def Ready (w V : Work) : Prop :=
  Admissible w V ∧ ∃ k l : Fin 3, V k + w k = V l

def HasSub (w : Work) : Prop :=
  ∃ (F : Work → ℝ) (B : ℝ), (∀ V, Ready w V → F V ≤ V 0 + B) ∧
    ∀ V, Ready w V → 1 - 1 / Real.exp 1 ≤ ∑ r, (F (update w r V) - F V) / w r

def OrderedSub : Prop :=
  ∀ (w : Work), (∀ i, 0 < w i) → ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    w a ≤ w b → w b ≤ w c → w c = 1 → HasSub w

end TwoServer
