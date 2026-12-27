module

public import Proofs.Epoch

@[expose] public section

/-! Enclosing the legal kernel of a certified plan. A miss interval may
be used only when the lower bound on the miss probability is positive. -/

noncomputable section
namespace TwoServer.Labels

open Filter Topology

variable (s : Labels)

def lower (w : Work) (n : ℕ) (i : Site) (h : List Site) (j : Site) :=
  max 0 (s.estimate w n i h j - s.radius w n)

def upper (w : Work) (n : ℕ) (i : Site) (h : List Site) (j : Site) :=
  min 1 (s.estimate w n i h j + s.radius w n)

def missLower (w : Work) (n : ℕ) (i : Site) (h : List Site) (r j : Site) :=
  if j = r then 0 else
    max 0 ((s.lower w n i (r :: h) j - s.upper w n i h j) / s.upper w n i h r)

def missUpper (w : Work) (n : ℕ) (i : Site) (h : List Site) (r j : Site) :=
  if j = r then 0 else
    min 1 ((s.upper w n i (r :: h) j - s.lower w n i h j) / s.lower w n i h r)

private theorem prob_le_one {f : Site → ℝ} (hn : ∀ k, 0 ≤ f k) (ht : ∑ k, f k = 1) (j : Site) :
    f j ≤ 1 := by
  rw [← ht]
  exact Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ j)

variable {w : Work} {i : Site} {p : Online.Plan}

theorem marginal_bounds (v : Online.Valid p i) (cert : s.Certifies w i p)
    (n : ℕ) (h : List Site) (j : Site) :
    s.lower w n i h j ≤ p h j ∧ p h j ≤ s.upper w n i h j := by
  obtain ⟨hl, hu⟩ := abs_le.mp (cert n h j)
  exact ⟨max_le (v.nonneg h j) (by linarith only [hu]),
    le_min (prob_le_one (v.nonneg h) (v.total h) j) (by linarith only [hl])⟩

/-- Multiply the candidate bounds by their positive denominators. This
also works when the lower estimate of the numerator is negative. -/
theorem miss_bounds (v : Online.Valid p i) (cert : s.Certifies w i p)
    (n : ℕ) (h : List Site) (r j : Site) (hlo : 0 < s.lower w n i h r) :
    s.missLower w n i h r j ≤ Online.kernel p h r r j ∧
      Online.kernel p h r r j ≤ s.missUpper w n i h r j := by
  by_cases hj : j = r
  · subst j
    simp [missLower, missUpper, v.kernel_serve]
  obtain ⟨lr, ur⟩ := s.marginal_bounds v cert n h r
  obtain ⟨lo, hi⟩ := s.marginal_bounds v cert n h j
  obtain ⟨lo', hi'⟩ := s.marginal_bounds v cert n (r :: h) j
  have hflow := v.kernel_flow h r j
  rw [Online.flow, ite_eq_right hj] at hflow
  have hn := v.kernel_nonneg h r r j
  have hu := prob_le_one (v.kernel_nonneg h r r) (v.kernel_total h r r) j
  simp only [missLower, missUpper, ite_eq_right hj]
  refine ⟨max_le hn ?_, le_min hu ?_⟩
  · rw [div_le_iff₀ (hlo.trans_le (lr.trans ur)), mul_comm]
    exact (sub_le_sub lo' hi).trans (hflow.ge.trans (mul_le_mul_of_nonneg_right ur hn))
  · rw [le_div_iff₀ hlo, mul_comm]
    exact (mul_le_mul_of_nonneg_right lr hn).trans (hflow.le.trans (sub_le_sub hi' lo))

theorem marginal_bounds_tendsto (v : Online.Valid p i) (cert : s.Certifies w i p)
    (hr : Tendsto (s.radius w) atTop (𝓝 0)) (h : List Site) (j : Site) :
    Tendsto (fun n => s.lower w n i h j) atTop (𝓝 (p h j)) ∧
      Tendsto (fun n => s.upper w n i h j) atTop (𝓝 (p h j)) := by
  have est : Tendsto (fun n => s.estimate w n i h j) atTop (𝓝 (p h j)) := by
    have hl := hr.const_sub (p h j)
    have hu := hr.const_add (p h j)
    rw [sub_zero] at hl
    rw [add_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    · intro n
      dsimp only
      linarith only [(abs_le.mp (cert n h j)).1]
    · intro n
      dsimp only
      linarith only [(abs_le.mp (cert n h j)).2]
  constructor
  · simpa only [lower, sub_zero, max_eq_right (v.nonneg h j)] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (est.sub hr)
  · simpa only [upper, add_zero, min_eq_right (prob_le_one (v.nonneg h) (v.total h) j)] using
      (tendsto_const_nhds (x := (1 : ℝ))).min (est.add hr)

/-- Every supported miss is eventually recognized. Both endpoints then
converge to its true conditional probability, even for j = r. -/
theorem miss_bounds_tendsto (v : Online.Valid p i) (cert : s.Certifies w i p)
    (hr : Tendsto (s.radius w) atTop (𝓝 0)) (h : List Site) (r j : Site) (hpos : 0 < p h r) :
    (∀ᶠ n in atTop, 0 < s.lower w n i h r) ∧
    Tendsto (fun n => s.missLower w n i h r j) atTop (𝓝 (Online.kernel p h r r j)) ∧
    Tendsto (fun n => s.missUpper w n i h r j) atTop (𝓝 (Online.kernel p h r r j)) := by
  obtain ⟨lr, ur⟩ := s.marginal_bounds_tendsto v cert hr h r
  refine ⟨lr.eventually_const_lt hpos, ?_⟩
  by_cases hj : j = r
  · subst j
    simp only [missLower, missUpper, ite_eq_left, v.kernel_serve]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  obtain ⟨lo, hi⟩ := s.marginal_bounds_tendsto v cert hr h j
  obtain ⟨lo', hi'⟩ := s.marginal_bounds_tendsto v cert hr (r :: h) j
  have hflow : (p (r :: h) j - p h j) / p h r = Online.kernel p h r r j := by
    simp [Online.kernel, Online.flow, hpos.ne', hj]
  constructor
  · simpa only [missLower, ite_eq_right hj, Pi.div_apply, hflow, max_eq_right (v.kernel_nonneg h r r j)]
      using (tendsto_const_nhds (x := (0 : ℝ))).max ((lo'.sub hi).div ur hpos.ne')
  · have hu := prob_le_one (v.kernel_nonneg h r r) (v.kernel_total h r r) j
    simpa only [missUpper, ite_eq_right hj, Pi.div_apply, hflow, min_eq_right hu] using
      (tendsto_const_nhds (x := (1 : ℝ))).min ((hi'.sub lo).div lr hpos.ne')

end TwoServer.Labels
