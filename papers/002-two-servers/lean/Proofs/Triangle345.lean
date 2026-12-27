module

public import Proofs.TwoServer

@[expose] public section

/-! A test of the certificate on the triangle with side lengths 3, 4 and 5. -/
namespace TwoServer.Triangle345

abbrev State := Fin 12

def triple {α : Type} (x y z : α) : Site → α
  | 0 => x
  | 1 => y
  | 2 => z

def weight : Site → Nat := triple 1 2 3

def dist (i j : Site) : Nat := if i = j then 0 else weight i + weight j

structure Row where
  dest : Site → State
  mass : Site → Nat
  credit : Site → Nat

-- Reproduce these rows with python3 code/probe.py --lean from the project root.
def table : State → Row
  | 0 => ⟨triple 0 0 1, triple 0 0 3207, triple 25071 30027 5247⟩
  | 1 => ⟨triple 8 2 1, triple 2161 1046 0, triple 11197 16153 31021⟩
  | 2 => ⟨triple 3 2 2, triple 3207 0 0, triple 8059 22927 27883⟩
  | 3 => ⟨triple 3 7 4, triple 0 2094 1113, triple 27061 12193 17149⟩
  | 4 => ⟨triple 4 5 4, triple 0 3207 0, triple 21496 6628 31408⟩
  | 5 => ⟨triple 6 5 2, triple 2571 0 636, triple 10603 25471 20515⟩
  | 6 => ⟨triple 6 0 4, triple 0 1246 1961, triple 31301 16433 11477⟩
  | 7 => ⟨triple 0 7 2, triple 716 0 2491, triple 18023 32891 8111⟩
  | 8 => ⟨triple 8 9 4, triple 0 2700 507, triple 24031 9163 24031⟩
  | 9 => ⟨triple 10 9 2, triple 1726 0 1481, triple 13983 28851 13983⟩
  | 10 => ⟨triple 10 0 11, triple 0 458 2749, triple 27361 22405 7537⟩
  | 11 => ⟨triple 4 2 11, triple 1016 2191 0, triple 14632 9676 34456⟩

def policy : Policy State where
  next s := (table s).dest
  mass s := (table s).mass
  credit s := (table s).credit

def start : Site → State := triple 2 4 0

theorem startsAt : ∀ i j : Site, policy.mass (start i) j = if i = j then 3207 else 0 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem valid : policy.Valid 3207 := by
  unfold Policy.Valid
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem bounds : policy.Bounds dist 4956 := by
  unfold Policy.Bounds
  decide +kernel

theorem allTraces (i : Site) (tr : Trace) (ok : Serves tr) :
    policy.cost dist (start i) (tr.map Prod.fst) ≤ 4956 * offline dist i tr + 8059 := by
  have initial : ∀ j : Site, policy.credit (start j) j ≤ 8059 := by decide +kernel
  exact Nat.le_trans (telescope bounds (start i) i tr ok) (Nat.add_le_add_left (initial i) _)

end TwoServer.Triangle345
