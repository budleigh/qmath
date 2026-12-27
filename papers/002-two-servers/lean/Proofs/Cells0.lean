module

public import Proofs.Check

@[expose] public section

/-! Exact integer coefficient evaluations. These use kernel reduction. -/
namespace TwoServer.Poly

set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

theorem cell000 : pass 0 0 0 = true := by decide +kernel
theorem cell001 : pass 0 0 1 = true := by decide +kernel
theorem cell002 : pass 0 0 2 = true := by decide +kernel
theorem cell003 : pass 0 0 3 = true := by decide +kernel
theorem cell004 : pass 0 0 4 = true := by decide +kernel
theorem cell010 : pass 0 1 0 = true := by decide +kernel
theorem cell011 : pass 0 1 1 = true := by decide +kernel
theorem cell012 : pass 0 1 2 = true := by decide +kernel
theorem cell013 : pass 0 1 3 = true := by decide +kernel
theorem cell014 : pass 0 1 4 = true := by decide +kernel
theorem cell015 : pass 0 1 5 = true := by decide +kernel
theorem cell016 : pass 0 1 6 = true := by decide +kernel
theorem cell020 : pass 0 2 0 = true := by decide +kernel
theorem cell021 : pass 0 2 1 = true := by decide +kernel
theorem cell022 : pass 0 2 2 = true := by decide +kernel
theorem cell023 : pass 0 2 3 = true := by decide +kernel

end TwoServer.Poly
