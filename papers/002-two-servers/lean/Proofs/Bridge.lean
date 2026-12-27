module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Proofs.Work
public import Proofs.Online

@[expose] public section

/-! The speed criterion for two servers. A potential on work vectors induces
a causal hole distribution. The comparison uses actual star distances at
each step, so the additive constant also works for limits of weights. -/
noncomputable section

namespace TwoServer

open Online

namespace Potential

variable {w : Work}

/-- Work histories are newest first, as are the histories of online policies. -/
def history (w : Work) (i : Site) : List Site → Work
  | [] => fun j => if j = i then 0 else w i
  | r :: h => update w r (history w i h)

theorem history_admissible (hw : ∀ j, 0 < w j) (i : Site) (h : List Site) :
    Admissible w (history w i h) := by
  induction h with
  | nil =>
    intro j k
    simp only [history]
    have hi := hw i
    have hj := hw j
    split_ifs <;> subst_vars <;> linarith
  | cons r h ih => exact ih.updated r

private theorem fixed_start (hw : ∀ j, 0 < w j) {i j : Site} (hne : j ≠ i) :
    update w j (history w i []) = history w i [] := by
  apply le_antisymm _ ((history_admissible hw i []).le_update j)
  intro k
  by_cases hk : k = j
  · subst k
    exact (update_le hne.symm).trans (by simp [history, hne])
  · exact (update_other hk).le

/-- Divide the potential gain by the weight of the requested site and
normalize by the speed. -/
def policy (P : Potential w) (i : Site) : Plan :=
  fun h r => ((P.H (update w r (history w i h)) - P.H (history w i h)) / w r) / P.speed

theorem valid (P : Potential w) (hw : ∀ j, 0 < w j) (hs : 0 < P.speed)
    (i : Site) : Valid (P.policy i) i := by
  have total (h : List Site) : ∑ j, P.policy i h j = 1 := by
    unfold policy
    simp only [div_eq_mul_inv _ P.speed, ← Finset.sum_mul,
      P.balance _ (history_admissible hw i h), mul_inv_cancel₀ hs.ne']
  constructor
  · have vanish (j : Site) (hne : j ≠ i) : P.policy i [] j = 0 := by
      simp [policy, fixed_start hw hne]
    intro j
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl, ← total [], Finset.sum_eq_single i]
      · exact fun k _ hk => vanish k hk
      · simp
    · rw [ite_eq_right hj, vanish j hj]
  · intro h j
    exact div_nonneg (div_nonneg (sub_nonneg.mpr
      (P.mono ((history_admissible hw i h).le_update j))) (hw j).le) hs.le
  · exact total
  · intro h r
    simp [policy, history]
  · intro h r j hj
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (P.cross _ (history_admissible hw i h) r j hj) (hw j).le) hs.le

def meanWeight (p : Plan) (w : Work) (h : List Site) : ℝ :=
  ∑ j, p h j * w j

/-- A miss pays twice the requested weight plus a change in mean weight. -/
theorem cost_identity {p : Plan} {i : Site} (hp : Valid p i)
    (w : Work) (h : List Site) (r : Site) :
    stepCost p w h r = 2 * p h r * w r +
      (meanWeight p w (r :: h) - meanWeight p w h) := by
  have term (j : Site) : flow p h r j * d w r j =
      (p (r :: h) j - p h j) * w r +
      (p (r :: h) j * w j - p h j * w j) +
      (if j = r then 2 * p h r * w r else 0) := by
    by_cases hj : j = r
    · subst j
      simp only [flow, d, ite_eq_left, hp.serve h r]
      ring
    · simp only [flow, d, ite_eq_right hj, ite_eq_right (Ne.symm hj)]
      ring
  simp only [stepCost, term, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, hp.total, sub_self, zero_mul, zero_add,
    Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left, meanWeight]
  ring

private def credit (P : Potential w) (i : Site) (h : List Site) (j : Site) : ℝ :=
  2 * (history w i h j - P.H (history w i h)) + w j -
    P.speed * meanWeight (P.policy i) w h

private theorem one_step (P : Potential w) (hw : ∀ j, 0 < w j)
    (hs : 0 < P.speed) (i : Site) (h : List Site) (r j k : Site) (hk : k ≠ r) :
    P.speed * stepCost (P.policy i) w h r + P.credit i (r :: h) k ≤
      d w j k + P.credit i h j := by
  have gain : P.speed * P.policy i h r * w r =
      P.H (update w r (history w i h)) - P.H (history w i h) := by
    unfold policy
    rw [mul_div_cancel₀ _ hs.ne', div_mul_cancel₀ _ (hw r).ne']
  have move : 2 * history w i h k + w k ≤
      d w j k + 2 * history w i h j + w j := by
    by_cases hjk : j = k
    · simp [d, hjk]
    · rw [d, ite_eq_right hjk]
      linarith only [history_admissible hw i h j k]
  rw [cost_identity (P.valid hw hs i)]
  simp only [credit, history, update_other hk]
  linarith only [move, gain]

private theorem weight_le (hw : ∀ j, 0 < w j) (j : Site) : w j ≤ ∑ k, w k :=
  Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j)

private theorem credit_floor (P : Potential w) (hw : ∀ j, 0 < w j)
    (hs : 0 < P.speed) (i : Site) (h : List Site) (j : Site) :
    0 ≤ P.credit i h j + (∑ k, w k) + P.speed * (∑ k, w k) := by
  have cap : P.H (history w i h) ≤ history w i h j + w j := by
    have hc : history w i h ≤ fun k => (0 : Work) k + (history w i h j + w j) :=
      fun k => by simpa using history_admissible hw i h j k
    simpa only [P.shift, P.zero, zero_add] using P.mono hc
  have hm : meanWeight (P.policy i) w h ≤ ∑ k, w k := by
    apply Finset.sum_le_sum
    intro k _
    have hpk : P.policy i h k ≤ 1 := by
      rw [← (P.valid hw hs i).total h]
      exact Finset.single_le_sum (fun l _ => (P.valid hw hs i).nonneg h l)
        (Finset.mem_univ k)
    exact mul_le_of_le_one_left (hw k).le hpk
  unfold credit
  linarith only [cap, weight_le hw j, mul_le_mul_of_nonneg_left hm hs.le]

private theorem trace_bound (P : Potential w) (hw : ∀ j, 0 < w j)
    (hs : 0 < P.speed) (i : Site) (h : List Site) (j : Site) (tr : Trace) (ok : Serves tr) :
    P.speed * cost (P.policy i) w h (tr.map Prod.fst) ≤
      Online.offline w j tr + P.credit i h j + (∑ k, w k) + P.speed * (∑ k, w k) := by
  induction tr generalizing h j with
  | nil => simpa [cost, Online.offline] using P.credit_floor hw hs i h j
  | cons pair tr ih =>
    obtain ⟨r, k⟩ := pair
    obtain ⟨hk, ok⟩ := ok
    simp only [List.map, cost, Online.offline, mul_add]
    linarith only [P.one_step hw hs i h r j k hk, ih (r :: h) k ok]

private theorem credit_start (P : Potential w) (hw : ∀ j, 0 < w j)
    (hs : 0 < P.speed) (i : Site) : P.credit i [] i ≤ ∑ k, w k := by
  have hz : (0 : Work) ≤ history w i [] := by
    intro k
    simp only [history, Pi.zero_apply]
    split
    · exact le_rfl
    · exact (hw i).le
  have hm : 0 ≤ meanWeight (P.policy i) w [] :=
    Finset.sum_nonneg (fun k _ => mul_nonneg ((P.valid hw hs i).nonneg [] k) (hw k).le)
  have hc := P.mono hz
  rw [P.zero] at hc
  have hzero : history w i [] i = 0 := by simp [history]
  unfold credit
  rw [hzero]
  linarith only [hc, mul_nonneg hs.le hm, weight_le hw i]

private theorem offline_nonneg (hw : ∀ j, 0 < w j) (i : Site) (tr : Trace) :
    0 ≤ Online.offline w i tr := by
  induction tr generalizing i with
  | nil => exact le_rfl
  | cons pair tr ih =>
    obtain ⟨r, j⟩ := pair
    apply add_nonneg _ (ih j)
    unfold d
    split
    · exact le_rfl
    · exact add_nonneg (hw i).le (hw j).le

/-- Keep the policy visible so the numerical estimates and the cost
inequality refer to the same plan. -/
theorem policy_bound (P : Potential w) (hw : ∀ j, 0 < w j)
    {v : ℝ} (hv : 0 < v) (hl : v ≤ P.speed) (i : Site) :
    ∀ tr, Serves tr → cost (P.policy i) w [] (tr.map Prod.fst) ≤
      (1 / v) * Online.offline w i tr + (2 * (∑ k, w k) / v + (∑ k, w k)) := by
  have hs := hv.trans_le hl
  intro tr ok
  have h1 : cost (P.policy i) w [] (tr.map Prod.fst) - (∑ k, w k) ≤
      (Online.offline w i tr + 2 * (∑ k, w k)) / P.speed := by
    apply (le_div_iff₀' hs).mpr
    linarith only [P.trace_bound hw hs i [] i tr ok, P.credit_start hw hs i]
  have hn := add_nonneg (offline_nonneg hw i tr)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Finset.sum_nonneg (s := Finset.univ)
      (fun k _ => (hw k).le)))
  have h2 := h1.trans (div_le_div_of_nonneg_left hn hv hl)
  rw [add_div] at h2
  rw [div_mul_eq_mul_div, one_mul]
  linarith only [h2]

/-- For a lower speed bound (v), the same additive constant works for
all potentials and initial configurations on this star. -/
theorem feasible (P : Potential w) (hw : ∀ j, 0 < w j)
    {v : ℝ} (hv : 0 < v) (hl : v ≤ P.speed) (i : Site) :
    Feasible w (1 / v) i (2 * (∑ k, w k) / v + (∑ k, w k)) :=
  ⟨P.policy i, P.valid hw (hv.trans_le hl) i, P.policy_bound hw hv hl i⟩

end Potential

/-- Transfer the speed estimate from strictly positive weights to arbitrary
star metrics, including collinear sites with a zero leg. -/
theorem fromSpeed
    (lower : ∀ w : Work, (∀ i, 0 < w i) → ∃ P : Potential w, 1 - 1 / Real.exp 1 ≤ P.speed)
    (w : Work) (hw : ∀ i, 0 ≤ w i) (i : Site) :
    ∃ B, Online.Feasible w (Real.exp 1 / (Real.exp 1 - 1)) i B := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hl : 0 < 1 - 1 / Real.exp 1 :=
    sub_pos.mpr ((div_lt_one (Real.exp_pos 1)).mpr he)
  have heq : Real.exp 1 / (Real.exp 1 - 1) = 1 / (1 - 1 / Real.exp 1) := by
    have he1 := sub_pos.mpr he
    have he0 := Real.exp_pos 1
    field_simp
  rw [heq]
  let B : Weight → ℝ := fun v => 2 * (∑ k, v k) / (1 - 1 / Real.exp 1) + (∑ k, v k)
  refine ⟨B w, Online.extend (B := B) (by unfold B; fun_prop) ?_ w hw⟩
  intro q hq
  have hp : ∀ j, 0 < (q j : ℝ) := fun j => Rat.cast_pos.mpr (hq j)
  obtain ⟨P, hP⟩ := lower (fun j => (q j : ℝ)) hp
  exact P.feasible hp hl hP i

end TwoServer
