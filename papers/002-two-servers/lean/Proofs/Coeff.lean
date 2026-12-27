module

public import Proofs.Poly

@[expose] public section

/-! A small, untrusted-computation-free coefficient test. Rows store
coefficients in increasing degree. Nesting rows adds indeterminates. -/
namespace TwoServer.Coeff

structure Row (A : Type) where
  data : List A

variable {A : Type}

instance [OfNat A n] : OfNat (Row A) n := ⟨⟨if n = 0 then [] else [OfNat.ofNat n]⟩⟩

def plus [Add A] : List A → List A → List A
  | [], q => q
  | p, [] => p
  | x::p, y::q => (x+y) :: plus p q

def times [Mul A] [Add A] [Zero A] (p : List A) : List A → List A
  | [] => []
  | a::q => plus (p.map (· * a)) (0 :: times p q)

instance [Add A] : Add (Row A) := ⟨fun p q => ⟨plus p.data q.data⟩⟩
instance [Add A] [Mul A] [Zero A] : Mul (Row A) :=
  ⟨fun p q => ⟨match p.data with | [] => [] | a :: p => times (a :: p) q.data⟩⟩
instance [Add A] [Sub A] [Zero A] : Sub (Row A) :=
  ⟨fun p q => ⟨plus p.data (q.data.map (0 - ·))⟩⟩

class Check (A : Type) where
  check : A → Bool

export Check (check)
instance : Check ℤ := ⟨fun n => decide (0 ≤ n)⟩
instance [Check A] : Check (Row A) := ⟨fun p => p.data.all check⟩

noncomputable section
variable [Add A] [Mul A] [Sub A] [∀ n, OfNat A n] [Check A]

structure Eval (A : Type) [Add A] [Mul A] [Sub A] [∀ n, OfNat A n] [Check A] where
  f : A → ℝ
  num : ∀ n : ℕ, f (OfNat.ofNat n) = (n : ℝ)
  add : ∀ a b, f (a+b) = f a + f b
  sub : ∀ a b, f (a-b) = f a - f b
  mul : ∀ a b, f (a*b) = f a * f b
  good : ∀ a, check a = true → 0 ≤ f a

def integer : Eval ℤ where
  f n := n
  num n := by change ((n : ℤ) : ℝ) = _; simp
  add a b := by simp
  sub a b := by simp
  mul a b := by simp
  good a h := by
    change decide (0 ≤ a) = true at h
    exact_mod_cast of_decide_eq_true h

namespace Eval
variable (e : Eval A) (x : ℝ)

def horner : List A → ℝ
  | [] => 0
  | a::p => e.f a + x * horner p

theorem plus_eval (p q : List A) :
    e.horner x (plus p q) = e.horner x p + e.horner x q := by
  induction p generalizing q with
  | nil => simp [plus, horner]
  | cons a p ih =>
    cases q with
    | nil => simp [plus, horner]
    | cons b q => rw [plus, horner, horner, horner, e.add, ih]; ring

theorem sub_eval (q : List A) :
    e.horner x (q.map (0 - ·)) = -e.horner x q := by
  induction q with
  | nil => simp [horner]
  | cons b q ih =>
    rw [List.map_cons, horner, horner, e.sub, e.num, ih]
    simp only [Nat.cast_zero]
    ring

theorem scale_eval (p : List A) (b : A) :
    e.horner x (p.map (· * b)) = e.horner x p * e.f b := by
  induction p with
  | nil => simp [horner]
  | cons a p ih =>
    rw [List.map_cons, horner, horner, e.mul, ih]
    ring

theorem times_eval (p q : List A) :
    e.horner x (times p q) = e.horner x p * e.horner x q := by
  induction q with
  | nil => simp [horner, times]
  | cons b q ih =>
    rw [times, plus_eval, scale_eval, horner, horner, e.num, ih]
    simp only [Nat.cast_zero]
    ring

def lift (hx : 0 ≤ x) : Eval (Row A) where
  f p := e.horner x p.data
  num n := by
    change e.horner x (if n = 0 then [] else [OfNat.ofNat n]) = _
    split
    · subst n; simp [horner]
    · simp [horner, e.num]
  add p q := e.plus_eval x p.data q.data
  sub p q := by
    change e.horner x (plus p.data (q.data.map (0 - ·))) = _
    rw [plus_eval, sub_eval, sub_eq_add_neg]
  mul p q := by
    obtain ⟨_ | ⟨a,p⟩⟩ := p
    · change e.horner x [] = e.horner x [] * _
      simp [horner]
    · exact e.times_eval x (a::p) q.data
  good p hp := by
    obtain ⟨p⟩ := p
    change p.all check = true at hp
    change 0 ≤ e.horner x p
    induction p with
    | nil => exact le_rfl
    | cons a p ih =>
      rw [List.all_cons, Bool.and_eq_true] at hp
      exact add_nonneg (e.good a hp.1) (mul_nonneg hx (ih hp.2))

end Eval
end
end TwoServer.Coeff
