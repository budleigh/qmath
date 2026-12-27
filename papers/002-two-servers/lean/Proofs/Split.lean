module

public import Proofs.Rays

@[expose] public section

/-! A subdivision tree compares two coordinates at a time. Each child
replaces the larger coordinate by the sum of the smaller one and a
nonnegative remainder. The same additions work on formal polynomials. -/

namespace TwoServer.Poly

def count (l j : ℕ) : ℕ :=
  match l, j with
  | 0, 0 => 5
  | 0, 1 => 7
  | 0, 2 => 4
  | 1, 0 => 4
  | 1, 1 => 3
  | _, _ => 1

def leaf {A : Type} [Add A] (l j i : ℕ) (a b c d : A) : A × A × A × A :=
  match l, j, i with
  | 0, 0, 0 => (a, ((((b+c)+c)+d)+c), c, d)
  | 0, 0, 1 => (a, (((b+(c+b))+d)+(c+b)), (c+b), d)
  | 0, 0, 2 => (a, ((b+d)+(c+b)), (c+b), d)
  | 0, 0, 3 => (a, (b+c), c, (d+b))
  | 0, 0, 4 => (a, b, (c+b), d)
  | 0, 1, 0 => ((a+d), (b+c), c, d)
  | 0, 1, 1 => (a, ((((b+c)+c)+d)+c), c, (d+a))
  | 0, 1, 2 => (a, (((b+(c+b))+d)+(c+b)), (c+b), (d+a))
  | 0, 1, 3 => (a, ((b+d)+(c+b)), (c+b), (d+a))
  | 0, 1, 4 => (a, (b+c), c, ((d+b)+a))
  | 0, 1, 5 => ((a+d), b, (c+b), d)
  | 0, 1, 6 => (a, b, (c+b), (d+a))
  | 0, 2, 0 => (a, b, (c+d), d)
  | 0, 2, 1 => ((a+d), b, c, (d+c))
  | 0, 2, 2 => (a, (b+d), c, ((d+a)+c))
  | 0, 2, 3 => (a, b, c, (((d+b)+a)+c))
  | 1, 0, 0 => ((a+b), ((b+d)+c), c, d)
  | 1, 0, 1 => (a, (((b+a)+d)+c), c, d)
  | 1, 0, 2 => (a, (b+c), c, (d+b))
  | 1, 0, 3 => (a, b, (c+b), d)
  | 1, 1, 0 => (a, (b+c), (c+d), d)
  | 1, 1, 1 => (a, b, ((c+b)+d), d)
  | 1, 1, 2 => (a, b, c, (d+c))
  | _, _, _ => (a,b,c,d)

theorem map_leaf {A B : Type} [Add A] [Add B]
    (f : A → B) (hf : ∀ a b, f (a+b) = f a + f b)
    (l j i : ℕ) (a b c d : A) :
    (f (leaf l j i a b c d).1, f (leaf l j i a b c d).2.1,
      f (leaf l j i a b c d).2.2.1, f (leaf l j i a b c d).2.2.2) =
      leaf l j i (f a) (f b) (f c) (f d) := by
  unfold leaf
  split <;> simp [hf]

def OnLeaves : Prop :=
  ∀ (l side j i : ℕ), l ≤ 3 → side ≤ 2 → j ≤ 2 → i < count l j →
    ∀ (n r s t u d : ℝ), (n = 27182 ∨ n = 27183) →
    0 ≤ r → 0 ≤ s → 0 ≤ t → 0 ≤ u → 0 ≤ d →
    let p := leaf l j i r s t u
    let q := Ray l j p.1 p.2.1 p.2.2.1 p.2.2.2
    0 ≤ test l side (n / 10000) (if l = 3 then 3 + d else (l : ℝ))
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

private def All (P : ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ a b c d, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → P a b c d

variable {P : ℝ → ℝ → ℝ → ℝ → Prop}

private theorem split01
    (left : All (fun a b c d => P (a+b) b c d))
    (right : All (fun a b c d => P a (b+a) c d)) : All P := by
  intro a b c d ha hb hc hd
  rcases le_total b a with h | h
  · simpa using left (a-b) b c d (sub_nonneg.mpr h) hb hc hd
  · simpa using right a (b-a) c d ha (sub_nonneg.mpr h) hc hd

private theorem split03
    (left : All (fun a b c d => P (a+d) b c d))
    (right : All (fun a b c d => P a b c (d+a))) : All P := by
  intro a b c d ha hb hc hd
  rcases le_total d a with h | h
  · simpa using left (a-d) b c d (sub_nonneg.mpr h) hb hc hd
  · simpa using right a b c (d-a) ha hb hc (sub_nonneg.mpr h)

private theorem split12
    (left : All (fun a b c d => P a (b+c) c d))
    (right : All (fun a b c d => P a b (c+b) d)) : All P := by
  intro a b c d ha hb hc hd
  rcases le_total c b with h | h
  · simpa using left a (b-c) c d ha (sub_nonneg.mpr h) hc hd
  · simpa using right a b (c-b) d ha hb (sub_nonneg.mpr h) hd

private theorem split13
    (left : All (fun a b c d => P a (b+d) c d))
    (right : All (fun a b c d => P a b c (d+b))) : All P := by
  intro a b c d ha hb hc hd
  rcases le_total d b with h | h
  · simpa using left a (b-d) c d ha (sub_nonneg.mpr h) hc hd
  · simpa using right a b c (d-b) ha hb hc (sub_nonneg.mpr h)

private theorem split23
    (left : All (fun a b c d => P a b (c+d) d))
    (right : All (fun a b c d => P a b c (d+c))) : All P := by
  intro a b c d ha hb hc hd
  rcases le_total d c with h | h
  · simpa using left a b (c-d) d ha hb (sub_nonneg.mpr h) hd
  · simpa using right a b c (d-c) ha hb hc (sub_nonneg.mpr h)

private theorem ofTree (l j : ℕ) (hj : j ≤ 2)
    (h : ∀ i, i < count l j → All (fun a b c d =>
      let p := leaf l j i a b c d
      P p.1 p.2.1 p.2.2.1 p.2.2.2)) : All P := by
  rcases l with _ | _ | l
  · rcases j with _ | _ | _ | j
    · exact split12
        (split13 (split12 (split12 (h 0 (by decide)) (h 1 (by decide)))
          (h 2 (by decide))) (h 3 (by decide)))
        (h 4 (by decide))
    · exact split12
        (split03 (h 0 (by decide))
          (split13 (split12 (split12 (h 1 (by decide)) (h 2 (by decide)))
            (h 3 (by decide))) (h 4 (by decide))))
        (split03 (h 5 (by decide)) (h 6 (by decide)))
    · exact split23 (h 0 (by decide))
        (split03 (h 1 (by decide)) (split13 (h 2 (by decide)) (h 3 (by decide))))
    · omega
  · rcases j with _ | _ | _ | j
    · exact split12 (split13 (split01 (h 0 (by decide)) (h 1 (by decide)))
        (h 2 (by decide))) (h 3 (by decide))
    · exact split23 (split12 (h 0 (by decide)) (h 1 (by decide))) (h 2 (by decide))
    · exact h 0 (by decide)
    · omega
  · exact h 0 (by simp [count])

theorem ofLeaves (h : OnLeaves) : OnCones := by
  intro l side j hl hs hj n a b c e d hn ha hb hc he hd
  let P := fun (r s t u : ℝ) =>
    let q := Ray l j r s t u
    0 ≤ test l side (n / 10000) (if l = 3 then 3+d else (l : ℝ))
      q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have allP : All P := by
    refine ofTree (P := P) l j hj ?_
    intro i hi r s t u hr hs' ht hu
    exact h l side j i hl hs hj hi n r s t u d hn hr hs' ht hu hd
  exact allP a b c e ha hb hc he

end TwoServer.Poly
