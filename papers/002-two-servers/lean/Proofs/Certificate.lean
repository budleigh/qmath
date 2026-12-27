module

public import Mathlib.Tactic.IntervalCases
public import Proofs.Reflect
public import Proofs.Cells0
public import Proofs.Cells1
public import Proofs.Cells20
public import Proofs.Cells21
public import Proofs.Cells22
public import Proofs.Cells30
public import Proofs.Cells31
public import Proofs.Cells32

@[expose] public section

namespace TwoServer.Poly

theorem certified : Certified := by
  apply ofCones
  apply ofLeaves
  apply checked
  intro l j i hl hj hi
  interval_cases l <;> interval_cases j <;> simp only [count] at hi <;> interval_cases i
  · exact cell000
  · exact cell001
  · exact cell002
  · exact cell003
  · exact cell004
  · exact cell010
  · exact cell011
  · exact cell012
  · exact cell013
  · exact cell014
  · exact cell015
  · exact cell016
  · exact cell020
  · exact cell021
  · exact cell022
  · exact cell023
  · exact cell100
  · exact cell101
  · exact cell102
  · exact cell103
  · exact cell110
  · exact cell111
  · exact cell112
  · exact cell120
  · exact cell200
  · exact cell210
  · exact cell220
  · exact cell300
  · exact cell310
  · exact cell320

end TwoServer.Poly
