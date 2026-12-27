module

public import Proofs.Check

@[expose] public section

/-! Exact integer coefficient evaluations. These use kernel reduction. -/
namespace TwoServer.Poly

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem cell300 : pass 3 0 0 = true := by decide +kernel

end TwoServer.Poly
