module

public import Proofs.Bridge

@[expose] public section

/-! Lower bound from an arbitrary potential of positive weights.
A contrary guarantee would allow an adversary to extend a fixed input
prefix by one request, gaining a uniform amount against the online law.
The request depends only on the policy and the prefix, never its random
choices. A traceback constructs a legal comparator on any such input. -/

noncomputable section
namespace TwoServer.Potential

open Online

variable {w : Work} {i : Site} {p : Plan}

/-- Trace cost including one optional move to the specified final hole. -/
private def via (w : Work) (k : Site) (i : Site) : Trace → ℝ
  | [] => d w i k
  | (_,j) :: tr => d w i j + via w k j tr

private theorem drop_last (hw : ∀ j, 0 < w j) (k i : Site) (tr : Trace) :
    Online.offline w i tr ≤ via w k i tr := by
  induction tr generalizing i with
  | nil =>
    simp only [Online.offline, via, d]
    split
    · exact le_rfl
    · exact add_nonneg (hw i).le (hw k).le
  | cons pair tr ih =>
    obtain ⟨_, j⟩ := pair
    exact add_le_add_right (ih j) _

private theorem via_append (w : Work) (r j k i : Site) (tr : Trace) :
    via w k i (tr ++ [(r,j)]) = via w j i tr + d w j k := by
  induction tr generalizing i with
  | nil => rfl
  | cons pair tr ih =>
    obtain ⟨_, a⟩ := pair
    simp only [List.cons_append, via, ih a, add_assoc]

private theorem serves_append {r j : Site} (hne : j ≠ r) (tr : Trace) (ok : Serves tr) :
    Serves (tr ++ [(r,j)]) := by
  induction tr with
  | nil => exact ⟨hne, trivial⟩
  | cons pair tr ih =>
    obtain ⟨_, _⟩ := pair
    exact ⟨ok.1, ih ok.2⟩

private theorem predecessor (w V : Work) (r k : Site) :
    ∃ j, j ≠ r ∧ 2 * V j + w j + d w j k = 2 * update w r V k + w k := by
  by_cases h : k = r
  · subst k
    obtain ⟨j, hj, eq⟩ := Finset.exists_mem_eq_inf' (others_nonempty r)
      (fun a => V a + w a)
    have hne := (Finset.mem_erase.mp hj).1
    refine ⟨j, hne, ?_⟩
    simp only [update, ite_eq_left, eq, d, ite_eq_right hne]
    ring
  · exact ⟨k, h, by simp [d, update_other h]⟩

private theorem traceback (w : Work) (i k : Site) (h : List Site) :
    ∃ tr : Trace, Serves tr ∧ tr.map Prod.fst = h.reverse ∧
      via w k i tr = 2 * history w i h k + w k - w i := by
  induction h generalizing k with
  | nil =>
    refine ⟨[], trivial, rfl, ?_⟩
    by_cases h : k = i
    · subst k
      simp [via, d, history]
    · simp only [via, d, history, ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring
  | cons r h ih =>
    obtain ⟨j, hj, eq⟩ := predecessor w (history w i h) r k
    obtain ⟨tr, ok, hr, hcost⟩ := ih j
    refine ⟨tr ++ [(r, j)], serves_append hj tr ok, by simp [hr], ?_⟩
    rw [via_append, hcost, history]
    linarith

private theorem cost_append (p : Plan) (w : Work) (h rs : List Site) (r : Site) :
    cost p w h (rs ++ [r]) = cost p w h rs + stepCost p w (rs.reverse ++ h) r := by
  induction rs generalizing h with
  | nil => simp [cost]
  | cons j rs ih => simp only [List.cons_append, cost, ih, List.reverse_cons,
      List.append_assoc, List.nil_append, add_assoc]

private theorem find_request (P : Potential w) (hw : ∀ j, 0 < w j)
    (i : Site) (hp : ∀ h, 1 ≤ ∑ r, p h r) (R δ : ℝ) (hδ : δ * (∑ r, 1 / w r) = 1 - R * P.speed)
    (h : List Site) :
    ∃ r, δ + R * (P.H (history w i (r :: h)) - P.H (history w i h)) ≤ p h r * w r := by
  by_contra! hn
  have hl (r : Site) :
      p h r < δ * (1 / w r) +
        R * ((P.H (update w r (history w i h)) - P.H (history w i h)) / w r) := by
    rw [← mul_div_assoc, mul_one, ← mul_div_assoc, ← add_div, lt_div_iff₀ (hw r)]
    exact hn r
  have ht := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun r _ => hl r)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hδ, P.balance _ (history_admissible hw i h)] at ht
  linarith only [ht, hp h]

private theorem bad_input (P : Potential w) (hw : ∀ j, 0 < w j)
    (i : Site) (hp : ∀ h, 1 ≤ ∑ r, p h r) (R δ : ℝ) (hδ : δ * (∑ r, 1 / w r) = 1 - R * P.speed)
    {C U : List Site → ℝ} (start : C [] = 0)
    (step : ∀ h r, C h + 2*p h r*w r + (U (r :: h) - U h) ≤ C (r :: h)) (n : ℕ) :
    ∃ h : List Site, 2*n*δ + 2*R*(P.H (history w i h) - P.H (history w i [])) +
      U h - U [] ≤ C h := by
  induction n with
  | zero => exact ⟨[], by simp [start]⟩
  | succ n ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨r, hr⟩ := P.find_request hw i hp R δ hδ h
    refine ⟨r :: h, ?_⟩
    rw [Nat.cast_succ]
    linarith only [hh, hr, step h r]

/-- A general lower bound. A history is a list of requests, newest first.
The masses p may count more than one missed site. U corrects for the
difference between the per-miss charge and the actual cost C. -/
theorem necessaryCost (P : Potential w) (hw : ∀ j, 0 < w j)
    {R B : ℝ} (hR : 0 ≤ R) (i : Site)
    (hp : ∀ h, 1 ≤ ∑ r, p h r)
    {C U : List Site → ℝ} (start : C [] = 0) (nonneg : ∀ h, 0 ≤ U h)
    (step : ∀ h r, C h + 2*p h r*w r + (U (r :: h) - U h) ≤ C (r :: h))
    (guarantee : ∀ tr : Trace, Serves tr →
      C (tr.map Prod.fst).reverse ≤ R * Online.offline w i tr + B) : 1 ≤ R * P.speed := by
  by_contra! hlt
  let Z := ∑ r, 1 / w r
  have hZ : 0 < Z :=
    Finset.sum_pos (fun r _ => one_div_pos.mpr (hw r)) Finset.univ_nonempty
  let δ := (1 - R * P.speed) / Z
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hZ
  let W := ∑ j, w j
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((B + U [] + 2*R*(W + P.H (history w i []))) / (2*δ))
  rw [div_lt_iff₀ (by positivity : 0 < 2*δ)] at hn
  obtain ⟨h, hh⟩ := P.bad_input hw i hp R δ (div_mul_cancel₀ _ hZ.ne') start step n
  obtain ⟨tr, ok, hreq, he⟩ := traceback w i i h
  have hu := guarantee tr ok
  rw [hreq, List.reverse_reverse] at hu
  have hcap : history w i h i - W ≤ P.H (history w i h) := by
    let x := history w i h i - W
    have hmin : (fun j => (0 : Work) j + x) ≤ history w i h := by
      intro j
      have hj : w j ≤ W := Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j)
      change 0 + (history w i h i - W) ≤ history w i h j
      linarith [history_admissible hw i h j i]
    have hmono := P.mono hmin
    rwa [P.shift, P.zero, zero_add] at hmono
  have ho : Online.offline w i tr ≤ 2 * (P.H (history w i h) + W) := by
    linarith only [drop_last hw i i tr, he, hcap]
  linarith only [hn, hh, hu, nonneg h, mul_le_mul_of_nonneg_left ho hR]

/-- A feasible policy must have ratio at least the reciprocal speed. -/
theorem necessary (P : Potential w) (hw : ∀ j, 0 < w j)
    {R B : ℝ} (hR : 0 ≤ R) (hf : Feasible w R i B) : 1 ≤ R * P.speed := by
  obtain ⟨p, hp, guarantee⟩ := hf
  refine P.necessaryCost hw hR i (p := p) (fun h => (hp.total h).ge)
    (C := fun h => cost p w [] h.reverse) (U := meanWeight p w) (B := B) rfl ?_ ?_ ?_
  · intro h
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hp.nonneg h j) (hw j).le)
  · intro h r
    rw [List.reverse_cons, cost_append, List.reverse_reverse, List.append_nil,
      cost_identity hp, add_assoc]
  · intro tr ok
    simpa using guarantee tr ok

end TwoServer.Potential
