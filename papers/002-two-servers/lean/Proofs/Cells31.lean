module

public import Proofs.Check

@[expose] public section

/-! Exact integer coefficient evaluations. These use kernel reduction. -/
namespace TwoServer.Poly

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem cell310 : pass 3 1 0 = true := by decide +kernel

end TwoServer.Poly
