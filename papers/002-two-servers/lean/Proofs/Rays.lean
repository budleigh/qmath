module

public import Proofs.Poly

@[expose] public section

noncomputable section
namespace TwoServer.Poly

/-- Cone coordinates for (x, y, final gap, remainder, excess over y).
With no completed cycle both weights also have to fit in the gap plus
remainder, so this level has its own subdivision. -/
def Ray (l j : ℕ) (r s t u : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  if l = 0 then
    match j with
    | 0 => (r+s+t, t+u+r, r+s, t+u, 0)
    | 1 => (r+s+t, t+u, s, r+t+u, r)
    | _ => (r+s+t, u, r+s, r+t+u, r+t)
  else
    match j with
    | 0 => (r+s, t+u, r, t, 0)
    | 1 => (r+s+t, u, r+s, r+u, r)
    | _ => (r+s+t, u, r, r+s+u, r+s)

def OnCones : Prop :=
  ∀ (l side j : ℕ), l ≤ 3 → side ≤ 2 → j ≤ 2 →
    ∀ (n r s t u d : ℝ), (n = 27182 ∨ n = 27183) →
    0 ≤ r → 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ d →
    let q := Ray l j r s t u
    0 ≤ test l side (n / 10000) (if l = 3 then 3 + d else (l : ℝ))
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

end TwoServer.Poly
