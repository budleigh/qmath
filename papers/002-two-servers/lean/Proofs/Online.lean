module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Proofs.TwoServer

@[expose] public section

/-! A policy records the law of the unoccupied site at every request prefix.
Histories are newest first. Future requests and comparator traces are in
chronological order. The policy has no input for the future or the horizon. -/

namespace TwoServer.Online

open Filter Topology

abbrev Weight := Site → ℝ
abbrev Plan := List Site → Site → ℝ

def d (w : Weight) (i j : Site) : ℝ :=
  if i = j then 0 else w i + w j

structure Valid (p : Plan) (i : Site) : Prop where
  start : ∀ j, p [] j = if j = i then 1 else 0
  nonneg : ∀ h j, 0 ≤ p h j
  total : ∀ h, ∑ j, p h j = 1
  serve : ∀ h r, p (r :: h) r = 0
  mono : ∀ h r j, j ≠ r → p h j ≤ p (r :: h) j

def flow (p : Plan) (h : List Site) (r j : Site) : ℝ :=
  if j = r then 0 else p (r :: h) j - p h j

def stepCost (p : Plan) (w : Weight) (h : List Site) (r : Site) : ℝ :=
  ∑ j, flow p h r j * d w r j

def cost (p : Plan) (w : Weight) (h : List Site) : List Site → ℝ
  | [] => 0
  | r :: rs => stepCost p w h r + cost p w (r :: h) rs

def offline (w : Weight) (i : Site) : Trace → ℝ
  | [] => 0
  | (_, j) :: tr => d w i j + offline w j tr

/-- One policy and additive bound for all comparator traces, including
comparators that change the unoccupied site on a hit. -/
def Feasible (w : Weight) (R : ℝ) (i : Site) (B : ℝ) : Prop :=
  ∃ p : Plan, Valid p i ∧ ∀ tr : Trace, Serves tr →
    cost p w [] (tr.map Prod.fst) ≤ R * offline w i tr + B

section Realization

variable {p : Plan} {i : Site}

theorem Valid.flow_nonneg (v : Valid p i) (h : List Site) (r j : Site) :
    0 ≤ flow p h r j := by
  by_cases eq : j = r
  · simp [flow, eq]
  · simpa [flow, eq] using v.mono h r j eq

theorem Valid.flow_total (v : Valid p i) (h : List Site) (r : Site) :
    ∑ j, flow p h r j = p h r := by
  have formula (j : Site) : flow p h r j =
      (p (r :: h) j - p h j) + (if j = r then p h j else 0) := by
    by_cases eq : j = r
    · simp [flow, eq, v.serve]
    · simp [flow, eq]
  simp_rw [formula]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, v.total, v.total]
  simp

/-- Conditional probability of hole j given hole k. The branch for a
zero-probability miss still specifies a legal distribution. -/
noncomputable def kernel (p : Plan) (h : List Site) (r k j : Site) : ℝ :=
  if k = r then
    if p h r = 0 then p (r :: h) j else flow p h r j / p h r
  else if j = k then 1 else 0

theorem kernel_hit (p : Plan) (h : List Site) (r k j : Site) (hit : k ≠ r) :
    kernel p h r k j = if j = k then 1 else 0 := by
  simp [kernel, hit]

theorem Valid.kernel_nonneg (v : Valid p i) (h : List Site) (r k j : Site) :
    0 ≤ kernel p h r k j := by
  unfold kernel
  split
  · split
    · exact v.nonneg _ _
    · exact div_nonneg (v.flow_nonneg h r j) (v.nonneg h r)
  · split <;> simp

theorem Valid.kernel_total (v : Valid p i) (h : List Site) (r k : Site) :
    ∑ j, kernel p h r k j = 1 := by
  by_cases miss : k = r
  · by_cases zero : p h r = 0
    · simp [kernel, miss, zero, v.total]
    · simp only [kernel, miss, ↓reduceIte, zero]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, v.flow_total, mul_inv_cancel₀ zero]
  · simp [kernel, miss]

theorem Valid.kernel_serve (v : Valid p i) (h : List Site) (r k : Site) :
    kernel p h r k r = 0 := by
  by_cases miss : k = r
  · simp [kernel, miss, flow, v.serve]
  · simp [kernel, miss, Ne.symm miss]

theorem Valid.kernel_flow (v : Valid p i) (h : List Site) (r j : Site) :
    p h r * kernel p h r r j = flow p h r j := by
  by_cases zero : p h r = 0
  · have bound := Finset.single_le_sum (s := Finset.univ)
      (fun k _ => v.flow_nonneg h r k) (Finset.mem_univ j)
    rw [v.flow_total, zero] at bound
    rw [zero, zero_mul, le_antisymm bound (v.flow_nonneg h r j)]
  · simp [kernel, zero, mul_div_cancel₀]

/-- The transition kernel realizes the entire prescribed family of marginals. -/
theorem Valid.kernel_next (v : Valid p i) (h : List Site) (r j : Site) :
    ∑ k, p h k * kernel p h r k j = p (r :: h) j := by
  have formula (k : Site) : p h k * kernel p h r k j =
      (if k = r then flow p h r j else 0) +
      (if k = j then (if k = r then 0 else p h k) else 0) := by
    by_cases miss : k = r
    · subst k
      simp [v.kernel_flow]
    · by_cases eq : k = j
      · subst k
        simp [kernel, miss]
      · simp [kernel, miss, eq, Ne.symm eq]
  simp_rw [formula]
  rw [Finset.sum_add_distrib]
  by_cases eq : j = r
  · simp [eq, flow, v.serve]
  · simp [eq, flow]

theorem Valid.kernel_step (v : Valid p i) (w : Weight) (h : List Site) (r : Site) :
    (∑ k, p h k * ∑ j, kernel p h r k j * d w k j) = stepCost p w h r := by
  rw [Finset.sum_eq_single r]
  · simp only [stepCost, Finset.mul_sum, ← mul_assoc, v.kernel_flow]
  · intro k _ hit
    have diag : d w k k = 0 := by simp [d]
    simp [kernel, hit, ite_mul, diag]
  · simp

/-- Exact expectation by conditioning on the next hole, for a fixed future
request list. Only the realized prefix and current hole enter the kernel. -/
noncomputable def expected (p : Plan) (w : Weight) (h : List Site) (k : Site) :
    List Site → ℝ
  | [] => 0
  | r :: rs => ∑ j, kernel p h r k j * (d w k j + expected p w (r :: h) j rs)

theorem Valid.expected_marginal (v : Valid p i) (w : Weight) (h rs : List Site) :
    ∑ k, p h k * expected p w h k rs = cost p w h rs := by
  induction rs generalizing h with
  | nil => simp [expected, cost]
  | cons r rs ih =>
    simp only [expected, cost, mul_add, Finset.sum_add_distrib]
    rw [v.kernel_step, ← ih (r :: h)]
    congr 1
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, v.kernel_next]

theorem Valid.expected_eq_cost (v : Valid p i) (w : Weight) (rs : List Site) :
    expected p w [] i rs = cost p w [] rs := by
  simpa [v.start, ite_mul] using v.expected_marginal w [] rs

end Realization

section Limit

private theorem approx_pos (w : Weight) (hw : ∀ j, 0 ≤ w j) :
    ∃ q : ℕ → Site → ℚ, (∀ n j, 0 < q n j) ∧
      Tendsto (fun n j => (q n j : ℝ)) atTop (𝓝 w) := by
  have ex (n : ℕ) (j : Site) :
      ∃ a : ℚ, w j < (a : ℝ) ∧ (a : ℝ) < w j + 1 / (n + 1 : ℝ) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q hqlo hqhi using ex
  refine ⟨q, fun n j => Rat.cast_pos.mp ((hw j).trans_lt (hqlo n j)), ?_⟩
  apply tendsto_pi_nhds.mpr
  intro j
  have hu := (tendsto_const_nhds (x := w j)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (hqlo n j).le) (fun n => (hqhi n j).le)

private theorem plan_subseq {i : Site} (P : ℕ → Plan) (hv : ∀ n, Valid (P n) i) :
    ∃ p : Plan, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 p) := by
  have hc : IsCompact {p : Plan | ∀ h j, p h j ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))
  have hm (n : ℕ) (h : List Site) (j : Site) : P n h j ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(hv n).nonneg h j, ?_⟩
    rw [← (hv n).total h]
    exact Finset.single_le_sum (fun k _ => (hv n).nonneg h k) (Finset.mem_univ j)
  obtain ⟨p, _, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := P) hm
  exact ⟨p, φ, hφ, hlim⟩

variable {P : ℕ → Plan} {p : Plan} {W : ℕ → Weight} {w : Weight}

private theorem valid_limit {i : Site} (hp : Tendsto P atTop (𝓝 p))
    (hv : ∀ n, Valid (P n) i) : Valid p i := by
  have hl (h : List Site) (j : Site) :
      Tendsto (fun n => P n h j) atTop (𝓝 (p h j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp h) j
  constructor
  · intro j
    exact tendsto_nhds_unique_of_eventuallyEq (hl [] j) tendsto_const_nhds
      (.of_forall fun n => (hv n).start j)
  · intro h j
    exact ge_of_tendsto (hl h j) (.of_forall fun n => (hv n).nonneg h j)
  · intro h
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_finsetSum Finset.univ fun j _ => hl h j) tendsto_const_nhds
      (.of_forall fun n => (hv n).total h)
  · intro h r
    exact tendsto_nhds_unique_of_eventuallyEq (hl (r :: h) r) tendsto_const_nhds
      (.of_forall fun n => (hv n).serve h r)
  · intro h r j hne
    exact le_of_tendsto_of_tendsto (hl h j) (hl (r :: h) j)
      (.of_forall fun n => (hv n).mono h r j hne)

private theorem distance_limit (hw : Tendsto W atTop (𝓝 w)) (i j : Site) :
    Tendsto (fun n => d (W n) i j) atTop (𝓝 (d w i j)) := by
  by_cases eq : i = j
  · simp [d, eq]
  · simp only [d, ite_eq_right eq]
    exact (tendsto_pi_nhds.mp hw i).add (tendsto_pi_nhds.mp hw j)

private theorem offline_limit (hw : Tendsto W atTop (𝓝 w)) (i : Site) (tr : Trace) :
    Tendsto (fun n => offline (W n) i tr) atTop (𝓝 (offline w i tr)) := by
  induction tr generalizing i with
  | nil => exact tendsto_const_nhds
  | cons pair tr ih =>
    obtain ⟨_, j⟩ := pair
    exact (distance_limit hw i j).add (ih j)

private theorem cost_limit (hp : Tendsto P atTop (𝓝 p)) (hw : Tendsto W atTop (𝓝 w))
    (h rs : List Site) :
    Tendsto (fun n => cost (P n) (W n) h rs) atTop (𝓝 (cost p w h rs)) := by
  induction rs generalizing h with
  | nil => exact tendsto_const_nhds
  | cons r rs ih =>
    have hflow (j : Site) :
        Tendsto (fun n => flow (P n) h r j) atTop (𝓝 (flow p h r j)) := by
      by_cases eq : j = r
      · simp [flow, eq]
      · simp only [flow, ite_eq_right eq]
        exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp (r :: h)) j).sub
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hp h) j)
    exact (tendsto_finsetSum Finset.univ fun j _ =>
      (hflow j).mul (distance_limit hw r j)).add (ih (r :: h))

/-- The subsequence is chosen once, before quantifying over traces. In
particular a zero weight need not be inverted anywhere in the limit. -/
theorem extend {R : ℝ} {i : Site} {B : Weight → ℝ} (hB : Continuous B)
    (hq : ∀ q : Site → ℚ, (∀ j, 0 < q j) →
      Feasible (fun j => (q j : ℝ)) R i (B (fun j => (q j : ℝ))))
    (w : Weight) (hw : ∀ j, 0 ≤ w j) : Feasible w R i (B w) := by
  obtain ⟨q, hqpos, hwlim⟩ := approx_pos w hw
  let W : ℕ → Weight := fun n j => q n j
  have hf (n : ℕ) : Feasible (W n) R i (B (W n)) := hq (q n) (hqpos n)
  unfold Feasible at hf
  choose P hv hb using hf
  obtain ⟨p, φ, hφ, hplim⟩ := plan_subseq P hv
  have hlim : Tendsto (W ∘ φ) atTop (𝓝 w) := hwlim.comp hφ.tendsto_atTop
  refine ⟨p, valid_limit hplim (fun n => hv (φ n)), ?_⟩
  intro tr ok
  exact le_of_tendsto_of_tendsto (cost_limit hplim hlim [] (tr.map Prod.fst))
    (((tendsto_const_nhds (x := R)).mul (offline_limit hlim i tr)).add
      ((hB.tendsto w).comp hlim))
    (.of_forall fun n => hb (φ n) tr ok)

end Limit

end TwoServer.Online
