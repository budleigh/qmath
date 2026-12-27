module

public import Std

@[expose] public section

/-! Integer certificates for the distribution of the unoccupied site.
A policy stores mass in units of 1 / denominator. Each step moves mass only
out of the requested site. The comparator may switch holes even on a hit. -/
namespace TwoServer

abbrev Site := Fin 3
abbrev Distance := Site → Site → Nat

def sum3 (f : Site → Nat) : Nat := f 0 + f 1 + f 2

structure Policy (S : Type) where
  next : S → Site → S
  mass : S → Site → Nat
  credit : S → Site → Nat

namespace Policy
variable {S : Type} (P : Policy S)

def flow (s : S) (r j : Site) : Nat :=
  P.mass (P.next s r) j - P.mass s j

def Valid (den : Nat) : Prop :=
  0 < den ∧ ∀ s : S, sum3 (P.mass s) = den ∧ ∀ r : Site,
    P.mass (P.next s r) r = 0 ∧
    (∀ j : Site, j ≠ r → P.mass s j ≤ P.mass (P.next s r) j) ∧
    sum3 (P.flow s r) = P.mass s r

def stepCost (d : Distance) (s : S) (r : Site) : Nat :=
  sum3 fun j => P.flow s r j * d r j

def Bounds (d : Distance) (num : Nat) : Prop :=
  ∀ (s : S) (r i j : Site), j ≠ r →
    P.stepCost d s r + P.credit (P.next s r) j ≤ num * d i j + P.credit s i

-- Only the requests, never the offline choices, drive the online policy.
def cost (d : Distance) (s : S) : List Site → Nat
  | [] => 0
  | r :: rs => P.stepCost d s r + cost d (P.next s r) rs

end Policy

-- A trace pairs each request with the comparator's hole after serving it.
abbrev Trace := List (Site × Site)

def Serves : Trace → Prop
  | [] => True
  | (r, j) :: rest => j ≠ r ∧ Serves rest

def offline (d : Distance) (i : Site) : Trace → Nat
  | [] => 0
  | (_, j) :: rest => d i j + offline d j rest

theorem telescope {S : Type} {P : Policy S} {d : Distance} {num : Nat}
    (bound : P.Bounds d num) (s : S) (i : Site) (tr : Trace) (ok : Serves tr) :
    P.cost d s (tr.map Prod.fst) ≤ num * offline d i tr + P.credit s i := by
  induction tr generalizing s i with
  | nil => simp [Policy.cost]
  | cons pair rest ih =>
    obtain ⟨r, j⟩ := pair
    obtain ⟨hne, tail⟩ := ok
    have step := bound s r i j hne
    have later := ih (P.next s r) j tail
    simp only [List.map, Policy.cost, offline, Nat.mul_add]
    omega

end TwoServer
