module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace TwoServer

def bonus (i k : ℝ) : ℝ :=
  (Real.exp 1 - 1) * i * k / (i+k) - min i k

def elbow (i k s : ℝ) : ℝ :=
  i / (1+i) * ((Real.exp 1 - 1) * i * s / (i+k) + max 0 (s - max 0 (i-k)))

structure Ramp where
  h : ℝ → ℝ → ℝ → ℝ
  zero : ∀ i k : ℝ, 0 < i → 0 < k → i ≤ 1 → k ≤ 1 → h i k 0 = 0
  one : ∀ i k : ℝ, 0 < i → 0 < k → i ≤ 1 → k ≤ 1 →
    h i k 1 = (Real.exp 1 - 1 + bonus i k) / (1+k)
  nonneg : ∀ i k : ℝ, 0 < i → 0 < k → i ≤ 1 → k ≤ 1 →
    ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ h i k t
  first : ∀ i k : ℝ, 0 < i → 0 < k → i ≤ 1 → k ≤ 1 →
    ∀ t, 0 ≤ t → t ≤ k → h i k t ≤ t
  step : ∀ i k : ℝ, 0 < i → 0 < k → i ≤ 1 → k ≤ 1 →
    ∀ t, 0 ≤ t → t + i ≤ 1 → h k i (t+i) ≤ i + (1+k) * h i k t
  terminal : ∀ i k : ℝ, 0 < i → 0 < k → i ≤ 1 → k ≤ 1 →
    ∀ s, 0 ≤ s → s ≤ i →
      Real.exp 1 - 1 + bonus i k + elbow i k s ≤ (1+k) * h i k (1-s) + Real.exp 1 * s

end TwoServer
