module

public import Proofs.Check

@[expose] public section

/-! Exact integer coefficient evaluations. These use kernel reduction. -/
namespace TwoServer.Poly

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem cell100 : pass 1 0 0 = true := by decide +kernel
theorem cell101 : pass 1 0 1 = true := by decide +kernel
theorem cell102 : pass 1 0 2 = true := by decide +kernel
theorem cell103 : pass 1 0 3 = true := by decide +kernel
theorem cell110 : pass 1 1 0 = true := by decide +kernel
theorem cell111 : pass 1 1 1 = true := by decide +kernel
theorem cell112 : pass 1 1 2 = true := by decide +kernel
theorem cell120 : pass 1 2 0 = true := by decide +kernel

end TwoServer.Poly
