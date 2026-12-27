module

public import Proofs.Miss
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! Sampling one conditional move. The same depth is used for the dyadic
cell of the draw and the certified kernel interval. Depths may grow along
any sequence tending to infinity. -/

noncomputable section
namespace TwoServer.Labels

open Filter Topology MeasureTheory

def lowerCell (n : ℕ) (u : ℝ) := (⌊(2 : ℝ)^n * u⌋ : ℝ) / (2 : ℝ)^n

def upperCell (n : ℕ) (u : ℝ) := ((⌊(2 : ℝ)^n * u⌋ : ℝ) + 1) / (2 : ℝ)^n

private theorem cell_bounds (n : ℕ) (u : ℝ) : lowerCell n u ≤ u ∧ u < upperCell n u := by
  have h : 0 < (2 : ℝ)^n := by positivity
  rw [lowerCell, upperCell, div_le_iff₀ h, lt_div_iff₀ h, mul_comm u]
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem cell_limits (u : ℝ) :
    Tendsto (fun n => lowerCell n u) atTop (𝓝 u) ∧
      Tendsto (fun n => upperCell n u) atTop (𝓝 u) := by
  have hd : Tendsto (fun n : ℕ => 1 / (2 : ℝ)^n) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have gap (n : ℕ) : upperCell n u = lowerCell n u + 1 / (2 : ℝ)^n := by
    rw [upperCell, lowerCell, add_div]
  have hl := hd.const_sub u
  rw [sub_zero] at hl
  have lo : Tendsto (fun n => lowerCell n u) atTop (𝓝 u) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    · intro n
      exact sub_le_iff_le_add.mpr ((cell_bounds n u).2.le.trans (gap n).le)
    · exact fun n => (cell_bounds n u).1
  exact ⟨lo, by simpa only [gap, add_zero] using lo.add hd⟩

variable (s : Labels) {w : Work} {i : Site} {p : Online.Plan}

def Accepts (w : Work) (i : Site) (h : List Site) (r j : Site) (d : ℕ → ℕ) (u : ℝ) : Prop :=
  ∃ k, 0 < s.lower w (d k) i h r ∧ upperCell (d k) u < s.missLower w (d k) i h r j

def Rejects (w : Work) (i : Site) (h : List Site) (r j : Site) (d : ℕ → ℕ) (u : ℝ) : Prop :=
  ∃ k, 0 < s.lower w (d k) i h r ∧ s.missUpper w (d k) i h r j < lowerCell (d k) u

/-- The two comparisons give opposite decisions. They leave only a draw
equal to the exact conditional probability unresolved. -/
theorem sampling_iff (v : Online.Valid p i) (cert : s.Certifies w i p)
    (hr : Tendsto (s.radius w) atTop (𝓝 0)) (h : List Site) (r j : Site) (hpos : 0 < p h r)
    (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) (u : ℝ) :
    (s.Accepts w i h r j d u ↔ u < Online.kernel p h r r j) ∧
    (s.Rejects w i h r j d u ↔ Online.kernel p h r r j < u) := by
  obtain ⟨pos, lo, hi⟩ := s.miss_bounds_tendsto v cert hr h r j hpos
  obtain ⟨left, right⟩ := cell_limits u
  constructor
  · constructor
    · rintro ⟨k, hp, hu⟩
      exact ((cell_bounds (d k) u).2.trans hu).trans_le (s.miss_bounds v cert _ h r j hp).1
    · intro hu
      exact (hd.eventually (pos.and (right.eventually_lt lo hu))).exists
  · constructor
    · rintro ⟨k, hp, hu⟩
      exact ((s.miss_bounds v cert _ h r j hp).2.trans_lt hu).trans_le (cell_bounds (d k) u).1
    · intro hu
      exact (hd.eventually (pos.and (hi.eventually_lt left hu))).exists

/-- The two other sites exhaust the possible new holes on a miss. -/
theorem kernel_pair (v : Online.Valid p i) (h : List Site) (r j k : Site)
    (hj : j ≠ r) (hk : k ≠ r) (hjk : j ≠ k) :
    Online.kernel p h r r j + Online.kernel p h r r k = 1 := by
  have all : ∀ a b c : Site, b ≠ a → c ≠ a → b ≠ c →
      (Finset.univ : Finset Site) = {a, b, c} := by decide
  have ht := v.kernel_total h r r
  rw [all r j k hj hk hjk, Finset.sum_insert (by simp [hj.symm, hk.symm]),
    Finset.sum_pair hjk, v.kernel_serve, zero_add] at ht
  exact ht

/-- With a uniform draw in [0,1), acceptance moves the hole to j and
rejection moves it to k. The chance of indecision is zero. -/
theorem sampling_volume (v : Online.Valid p i) (cert : s.Certifies w i p)
    (hr : Tendsto (s.radius w) atTop (𝓝 0)) (h : List Site) (r j k : Site) (hpos : 0 < p h r)
    (hj : j ≠ r) (hk : k ≠ r) (hjk : j ≠ k) (d : ℕ → ℕ) (hd : Tendsto d atTop atTop) :
    volume {u ∈ Set.Ico (0 : ℝ) 1 | s.Accepts w i h r j d u} =
      ENNReal.ofReal (Online.kernel p h r r j) ∧
    volume {u ∈ Set.Ico (0 : ℝ) 1 | s.Rejects w i h r j d u} =
      ENNReal.ofReal (Online.kernel p h r r k) ∧
    volume {u ∈ Set.Ico (0 : ℝ) 1 | ¬ s.Accepts w i h r j d u ∧ ¬ s.Rejects w i h r j d u} = 0 := by
  have dec := s.sampling_iff v cert hr h r j hpos d hd
  have total := kernel_pair v h r j k hj hk hjk
  have lo := v.kernel_nonneg h r r j
  have hi : Online.kernel p h r r j ≤ 1 := by linarith only [total, v.kernel_nonneg h r r k]
  have accept : {u ∈ Set.Ico (0 : ℝ) 1 | s.Accepts w i h r j d u} =
      Set.Ico 0 (Online.kernel p h r r j) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, (dec u).1]
    exact ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, x.2.trans_le hi⟩, x.2⟩⟩
  have reject : {u ∈ Set.Ico (0 : ℝ) 1 | s.Rejects w i h r j d u} =
      Set.Ioo (Online.kernel p h r r j) 1 := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_Ioo, (dec u).2]
    exact ⟨fun x => ⟨x.2, x.1.2⟩, fun x => ⟨⟨lo.trans x.1.le, x.2⟩, x.1⟩⟩
  refine ⟨by rw [accept, Real.volume_Ico, sub_zero], ?_, ?_⟩
  · rw [reject, Real.volume_Ioo, show 1 - Online.kernel p h r r j =
      Online.kernel p h r r k by linarith only [total]]
  · apply measure_mono_null _ (measure_singleton (Online.kernel p h r r j))
    intro u hu
    exact le_antisymm (le_of_not_gt (fun x => hu.2.2 ((dec u).2.mpr x)))
      (le_of_not_gt (fun x => hu.2.1 ((dec u).1.mpr x)))

end TwoServer.Labels
