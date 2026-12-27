module

public import Proofs.Converse
public import Proofs.General

@[expose] public section

/-! The exact competitive ratio for a fixed positive star. The criterion
uses the same causal kernels and labeled comparators as the uniform bound. -/

noncomputable section
namespace TwoServer

/-- Every finite request word admits a labeled serving schedule. -/
theorem exists_covering_schedule (rs : List Site) :
    ∃ s : Schedule, Covers s ∧ s.map Prod.fst = rs := by
  induction rs with
  | nil => exact ⟨[], trivial, rfl⟩
  | cons r rs ih =>
    obtain ⟨s, ok, he⟩ := ih
    exact ⟨(r, r, r) :: s, ⟨.inl rfl, ok⟩, by simp [he]⟩

/-- A deterministic witness for the general model sends the first server
to each request and leaves the second at its initial site. -/
theorem motion_nonempty (a b : Site) : Nonempty (Motion a b) := by
  let p : List Site → Positions := fun h => (h.headD a, b)
  refine ⟨⟨fun h x => if x = p h then 1 else 0,
    fun h r x y => if x = p h then (if y = (r, b) then 1 else 0) else 0,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x; rfl
  · intro h r x y; split_ifs <;> simp
  · intro h r x; by_cases he : x = p h <;> simp [he]
  · intro h r y; simp [p]
  · intro h r x y h₁ _
    have hy : y ≠ (r, b) := by
      intro he
      subst y
      exact h₁ rfl
    simp [hy]

/-- A nonnegative ratio is achievable exactly when its product with the
potential's drift is at least one. -/
theorem competitive_iff_speed {w : Work} (hw : ∀ j, 0 < w j) (P : Potential w)
    {R : ℝ} (hR : 0 ≤ R) (i : Site) :
    Competitive (Online.d w) R i ↔ 1 ≤ R * P.speed := by
  constructor
  · intro hc
    obtain ⟨_, hf⟩ := hc.feasible
    exact P.necessary hw hR hf
  intro h
  have hRpos : 0 < R := by
    by_contra! he
    rw [le_antisymm he hR, zero_mul] at h
    norm_num at h
  have hspeed : 1 / R ≤ P.speed := by
    rw [div_le_iff₀ hRpos, mul_comm]
    exact h
  obtain ⟨p, hp, hcost⟩ := P.feasible hw (one_div_pos.mpr hRpos) hspeed i
  let B := 2 * (∑ k, w k) / (1 / R) + (∑ k, w k)
  have hm : Metric3 (Online.d w) := by
    constructor
    · simp [Online.d]
    · intro a b
      by_cases he : a = b
      · subst b; rfl
      · simp [Online.d, he, Ne.symm he, add_comm]
    · intro a b c
      unfold Online.d
      have ha := hw a
      have hb := hw b
      have hc := hw c
      split_ifs <;> subst_vars <;> first | contradiction | linarith
  rw [one_div_one_div] at hcost
  refine ⟨Online.kernel p, max 0 B, hp.legal, le_max_left _ _, ?_⟩
  intro x y pair s ok
  exact (hp.travel_bound hm rfl hR hcost x y pair s ok).trans
    (add_le_add_right (le_max_right 0 B) _)

end TwoServer
