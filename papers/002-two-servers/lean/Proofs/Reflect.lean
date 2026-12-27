module

public import Proofs.Check
public import Proofs.Cones

@[expose] public section

/-! Evaluation of the integer coefficient checks gives inequalities for all
real points of the corresponding cones. -/
noncomputable section

namespace TwoServer.Poly
open Coeff

variable {A : Type} [Add A] [Mul A] [Sub A] [∀ n, OfNat A n] [Check A]

theorem eval_test (e : Eval A) (l side : ℕ) (E m x y u v Z : A) :
    e.f (test l side E m x y u v Z) =
      test l side (e.f E) (e.f m) (e.f x) (e.f y) (e.f u) (e.f v) (e.f Z) := by
  rcases l with _ | _ | _ | l <;> rcases side with _ | _ | side <;>
    simp only [test, e.add, e.mul, e.sub, e.num, Nat.cast_ofNat, Nat.cast_one]

theorem eval_rays (e : Eval A) (l j : ℕ) (r s t u : A) :
    let z := rays l j r s t u
    (e.f z.1, e.f z.2.1, e.f z.2.2.1, e.f z.2.2.2.1, e.f z.2.2.2.2) =
      Ray l j (e.f r) (e.f s) (e.f t) (e.f u) := by
  by_cases h : l = 0 <;> rcases j with _ | _ | j <;>
    simp [rays, Ray, h, e.add, e.num]

def interp (r s t u d : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hd : 0 ≤ d) : Eval P :=
  ((((integer.lift d hd).lift u hu).lift t ht).lift s hs).lift r hr

theorem eval_var (e : Eval A) (x : ℝ) (hx : 0 ≤ x) :
    (e.lift x hx).f ⟨[0,1]⟩ = x := by
  change e.horner x [0,1] = x
  rw [Eval.horner, Eval.horner, Eval.horner, e.num 0, e.num 1]
  simp

theorem eval_single (e : Eval A) (x : ℝ) (hx : 0 ≤ x) (a : A) :
    (e.lift x hx).f ⟨[a]⟩ = e.f a := by
  change e.horner x [a] = _
  simp [Eval.horner]

theorem eval_vars (r s t u d : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    let e := interp r s t u d hr hs ht hu hd
    e.f varR = r ∧ e.f varS = s ∧ e.f varT = t ∧ e.f varU = u ∧ e.f varD = d := by
  simp [interp, varR, varS, varT, varU, varD, eval_var, eval_single]

theorem eval_expansion (e : Eval P) (l j i side : ℕ) (c : P) :
    let p := leaf l j i (e.f varR) (e.f varS) (e.f varT) (e.f varU)
    let q := Ray l j p.1 p.2.1 p.2.2.1 p.2.2.2
    e.f (expansion l j i side c) =
      test l side (e.f c) (if l = 3 then 3 + e.f varD else (l:ℝ))
        q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  rw [← map_leaf e.f e.add]
  dsimp only
  rw [← eval_rays e]
  simp only [expansion, eval_test, apply_ite e.f, e.add, e.num, Nat.cast_ofNat]

theorem checked (all : ∀ l j i, l ≤ 3 → j ≤ 2 → i < count l j → pass l j i = true) :
    OnLeaves := by
  intro l side j i hl hside hj hi n r s t u d hn hr hs ht hu hd
  let e := interp r s t u d hr hs ht hu hd
  have chk := List.all_eq_true.mp (all l j i hl hj hi) side
    (by simp; omega)
  rw [Bool.and_eq_true] at chk
  obtain ⟨ca, cb⟩ := chk
  have key : 0 ≤ n * e.f (expansion l j i side 1) -
      (n - 10000) * e.f (expansion l j i side 0) := by
    rcases hn with rfl | rfl
    · have a := e.good _ ca
      rw [e.sub, e.mul, e.mul, e.num, e.num] at a
      norm_num at a ⊢
      exact a
    · have b := e.good _ cb
      rw [e.sub, e.mul, e.mul, e.num, e.num] at b
      norm_num at b ⊢
      exact b
  obtain ⟨er, es, et, eu, ed⟩ := eval_vars r s t u d hr hs ht hu hd
  rw [eval_expansion, eval_expansion, e.num 1, e.num 0] at key
  simp only [e, er, es, et, eu, ed, Nat.cast_one, Nat.cast_zero] at key
  let p := leaf l j i r s t u
  let q := Ray l j p.1 p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨a, b, ha⟩ := test_affine l side (if l = 3 then 3+d else (l:ℝ))
    q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  dsimp only [q,p] at ha
  dsimp only
  rw [ha 1, ha 0] at key
  rw [ha]
  linarith

end TwoServer.Poly
