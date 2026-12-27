module

public import Proofs.Metric
public import Proofs.Sharp

@[expose] public section

/-! Sharpness for the same strategies and comparators as the upper bound.
Propagating the kernel from its initial hole gives the marginals. A hole
trace lifts to two labeled servers at exactly the same travel cost. -/

noncomputable section
namespace TwoServer

namespace Legal

variable {K : Strategy}

/-- The distribution of the hole after each history, newest request first. -/
def marginal (K : Strategy) (i : Site) : Online.Plan
  | [], j => if j = i then 1 else 0
  | r :: h, j => ∑ k, marginal K i h k * K h r k j

private theorem transition (hK : Legal K) (i : Site) (h : List Site) (r j : Site)
    (hj : j ≠ r) :
    marginal K i (r :: h) j = marginal K i h j + marginal K i h r * K h r r j := by
  have term (k : Site) :
      marginal K i h k * K h r k j =
        (if k = j then marginal K i h j else 0) +
        (if k = r then marginal K i h r * K h r r j else 0) := by
    by_cases hr : k = r
    · subst k
      simp [hj.symm]
    · by_cases he : k = j
      · subst k
        simp [hK.hit h r j j hj, hj]
      · simp [hK.hit h r k j hr, hr, he, Ne.symm he]
  rw [marginal]
  refine Eq.trans (Finset.sum_congr rfl (fun k _ => term k)) ?_
  simp [Finset.sum_add_distrib]

theorem valid (hK : Legal K) (i : Site) : Online.Valid (marginal K i) i := by
  have hn (h : List Site) (j : Site) : 0 ≤ marginal K i h j := by
    induction h generalizing j with
    | nil => simp [marginal]; split <;> simp
    | cons r h ih =>
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih k) (hK.nonneg h r k j))
  refine ⟨fun _ => rfl, hn, ?_, ?_, ?_⟩
  · intro h
    induction h with
    | nil => simp [marginal]
    | cons r h ih =>
      simp only [marginal]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hK.total, mul_one, ih]
  · intro h r
    simp [marginal, hK.serves]
  · intro h r j hj
    rw [hK.transition i h r j hj]
    exact le_add_of_nonneg_right (mul_nonneg (hn h r) (hK.nonneg h r r j))

private theorem step (hK : Legal K) (i : Site) (w : Work) (h : List Site) (r : Site) :
    (∑ k, marginal K i h k * ∑ j, K h r k j * Online.d w k j) =
      Online.stepCost (marginal K i) w h r := by
  rw [Finset.sum_eq_single r]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hr : j = r
    · subst j
      simp [Online.d]
    · rw [← mul_assoc, Online.flow, ite_eq_right hr, hK.transition i h r j hr,
        add_sub_cancel_left]
  · intro k _ hk
    have hd : Online.d w k k = 0 := by simp [Online.d]
    simp [hK.hit h r k _ hk, ite_mul, hd]
  · simp

private theorem expected (hK : Legal K) (i : Site) (w : Work) (h rs : List Site) :
    ∑ k, marginal K i h k * expectedTravel K (Online.d w) h k rs =
      Online.cost (marginal K i) w h rs := by
  induction rs generalizing h with
  | nil => simp [expectedTravel, Online.cost]
  | cons r rs ih =>
    simp only [expectedTravel, Online.cost, mul_add, Finset.sum_add_distrib]
    rw [hK.step, ← ih (r :: h)]
    congr 1
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, marginal]

theorem marginal_cost (hK : Legal K) (i : Site) (w : Work) (rs : List Site) :
    expectedTravel K (Online.d w) [] i rs = Online.cost (marginal K i) w [] rs := by
  simpa [marginal, ite_mul] using hK.expected i w [] rs

end Legal

private theorem locate : ∀ i x y r : Site, PairAt i x y → i ≠ r → r = x ∨ r = y := by
  unfold PairAt
  decide

/-- Move the server at the new hole to the old one, keeping the other label
fixed. This works even if the hole changes on a hit. -/
theorem lift_trace (w : Work) (tr : Trace) (ok : Serves tr)
    (i x y : Site) (pair : PairAt i x y) :
    ∃ s : Schedule, Covers s ∧ s.map Prod.fst = tr.map Prod.fst ∧
      travel (Online.d w) x y s = Online.offline w i tr := by
  induction tr generalizing i x y with
  | nil => exact ⟨[], trivial, rfl, rfl⟩
  | cons entry tr ih =>
    obtain ⟨r, j⟩ := entry
    obtain ⟨hj, ok⟩ := ok
    by_cases hit : i = j
    · subst j
      obtain ⟨s, hs, hreq, he⟩ := ih ok i x y pair
      refine ⟨(r,x,y) :: s, ⟨locate i x y r pair hj, hs⟩, by simp [hreq], ?_⟩
      rw [travel, he, Online.offline]
      simp [Online.d]
    rcases locate i x y j pair hit with hx | hy
    · subst j
      have next : PairAt x i y := ⟨pair.1.symm, pair.2.2, pair.2.1⟩
      obtain ⟨s, hs, hreq, he⟩ := ih ok x i y next
      refine ⟨(r,i,y) :: s, ⟨locate x i y r next hj, hs⟩, by simp [hreq], ?_⟩
      rw [travel, he, Online.offline]
      simp [Online.d, pair.1, pair.1.symm, add_comm]
    · subst j
      have next : PairAt y x i := ⟨pair.2.2.symm, pair.2.1.symm, pair.1.symm⟩
      obtain ⟨s, hs, hreq, he⟩ := ih ok y x i next
      refine ⟨(r,x,i) :: s, ⟨locate y x i r next hj, hs⟩, by simp [hreq], ?_⟩
      rw [travel, he, Online.offline]
      simp [Online.d, pair.2.1, pair.2.1.symm, add_comm]

theorem Competitive.feasible {w : Work} {R : ℝ} {i : Site}
    (hc : Competitive (Online.d w) R i) : ∃ B, Online.Feasible w R i B := by
  obtain ⟨K, B, hK, _, hb⟩ := hc
  have complement : ∀ j, ∃ x y, PairAt j x y := by unfold PairAt; decide
  obtain ⟨x,y,pair⟩ := complement i
  refine ⟨B, Legal.marginal K i, hK.valid i, ?_⟩
  intro tr ok
  obtain ⟨s, hs, hr, he⟩ := lift_trace w tr ok i x y pair
  have h := hb x y pair s hs
  rwa [hr, he, hK.marginal_cost] at h

theorem noSmaller (R : ℝ) (hR : 1 ≤ R) (hlt : R < Real.exp 1 / (Real.exp 1 - 1)) :
    ∃ δ : Site → Site → ℝ, Metric3 δ ∧ (∀ x y, x ≠ y → 0 < δ x y) ∧
      ∀ i, ¬ Competitive δ R i := by
  obtain ⟨w, hw, fail⟩ := sharp R hR hlt
  refine ⟨Online.d w, ?_, ?_, ?_⟩
  · constructor
    · simp [Online.d]
    · intro i j
      by_cases h : i = j
      · subst j; rfl
      · simp [Online.d, h, Ne.symm h, add_comm]
    · intro i j k
      unfold Online.d
      have hi := hw i
      have hj := hw j
      have hk := hw k
      split_ifs <;> subst_vars <;> first | contradiction | linarith
  · intro x y h
    rw [Online.d, ite_eq_right h]
    exact add_pos (hw x) (hw y)
  · intro i h
    obtain ⟨B, hf⟩ := h.feasible
    exact fail i B hf

end TwoServer
