module

public import Proofs.Ramp

@[expose] public section

noncomputable section
namespace TwoServer

/-- The full, unadjusted ramp on period m with remainder z.
All quantities are scaled by exp 1. -/
def rawRamp (i k : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  (i + k + i^2) / (i + k + i*k) * (((1+i)*(1+k))^m - 1) +
    ((1+i)*(1+k))^m * (z + i * max 0 (z-k))

/-- Scalar end condition. The remainder is explicit to avoid floors. -/
def TerminalBound : Prop :=
  ∀ i k : ℝ, 0 < i → 0 < k → i ≤ 1 → k ≤ 1 →
    ∀ s : ℝ, 0 ≤ s → s ≤ i →
    ∀ (m : ℕ) (z : ℝ), 0 ≤ z → z ≤ i+k → 1-s = (m : ℝ)*(i+k) + z →
      Real.exp 1 - 1 + bonus i k + elbow i k s ≤
        (1+k) * rawRamp i k m z + Real.exp 1 * s

end TwoServer
