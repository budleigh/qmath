module

public import Proofs.Ready

@[expose] public section

/-! A comparison principle for the speed and reduction to a largest leg of
one. The infimum argument works even for discontinuous subsolutions. -/

noncomputable section
namespace TwoServer

private theorem update_attained (w V : Work) (r : Fin 3) :
    ∃ k, k ≠ r ∧ update w r V r = V k + w k := by
  obtain ⟨k, hk, eq⟩ := Finset.exists_mem_eq_inf' (others_nonempty r)
    (fun j => V j + w j)
  exact ⟨k, (Finset.mem_erase.mp hk).1, by simpa [update] using eq⟩

theorem Admissible.ready_update {w V : Work} (h : Admissible w V) (r : Fin 3) :
    Ready w (update w r V) := by
  obtain ⟨k, hk, eq⟩ := update_attained w V r
  exact ⟨h.updated r, k, r, by rw [update_other hk, eq]⟩

/-- If the subsolution's drift exceeded the potential's, the difference H−F
would have a uniform downward drift despite having a finite lower bound. -/
theorem HasSub.compare {w : Work} (sub : HasSub w) (hw : ∀ i, 0 < w i)
    (H : Work → ℝ) (C speed : ℝ)
    (lower : ∀ V, Admissible w V → V 0 - C ≤ H V)
    (balance : ∀ V, Admissible w V → ∑ r, (H (update w r V) - H V) / w r = speed) :
    1 - 1 / Real.exp 1 ≤ speed := by
  obtain ⟨F, B, hF, step⟩ := sub
  let D : Work → ℝ := fun V => H V - F V
  let S := D '' {V | Ready w V}
  let Z := ∑ r, 1 / w r
  have hZ : 0 < Z :=
    Finset.sum_pos (fun r _ => one_div_pos.mpr (hw r)) Finset.univ_nonempty
  have h0 : Admissible w 0 := fun j _ => by simpa using (hw j).le
  have hne : S.Nonempty :=
    ⟨_, update w 0 0, h0.ready_update 0, rfl⟩
  have hbd : BddBelow S := by
    refine bddBelow_def.mpr ⟨-C - B, ?_⟩
    rintro _ ⟨V, hV, rfl⟩
    change Ready w V at hV
    unfold D
    linarith [lower V hV.1, hF V hV]
  -- Compare each successor's difference with the same infimum. This gives
  -- a new lower bound on S, and hence on its infimum, with no minimizer.
  have hshift : sInf S + (1 - 1 / Real.exp 1 - speed) / Z ≤ sInf S := by
    apply le_csInf hne
    rintro _ ⟨V, hV, rfl⟩
    change Ready w V at hV
    rw [← le_sub_iff_add_le', div_le_iff₀ hZ]
    refine (sub_le_sub_right (step V hV) speed).trans ?_
    rw [← balance V hV.1, ← Finset.sum_sub_distrib]
    unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    have hinf : sInf S ≤ D (update w r V) :=
      csInf_le hbd ⟨_, hV.1.ready_update r, rfl⟩
    rw [div_sub_div_same, mul_one_div]
    apply div_le_div_of_nonneg_right _ (hw r).le
    unfold D at hinf ⊢
    linarith
  have h : (1 - 1 / Real.exp 1 - speed) / Z ≤ 0 := by linarith
  rw [div_le_iff₀ hZ, zero_mul] at h
  exact sub_nonpos.mp h

private theorem sorted_sites (w : Work) :
    ∃ a b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ w a ≤ w b ∧ w b ≤ w c := by
  rcases le_total (w 0) (w 1) with h01 | h10
  · rcases le_total (w 1) (w 2) with h12 | h21
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
    rcases le_total (w 0) (w 2) with h02 | h20
    · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h21⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, h20, h01⟩
  · rcases le_total (w 0) (w 2) with h02 | h20
    · exact ⟨1, 0, 2, by decide, by decide, by decide, h10, h02⟩
    rcases le_total (w 1) (w 2) with h12 | h21
    · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h20⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, h21, h10⟩

private theorem scale_update (w V : Work) {s : ℝ} (hs : 0 < s) (r : Fin 3) :
    (fun j => s * update (fun k => w k / s) r V j) =
      update w r (fun k => s * V k) := by
  ext j
  by_cases h : j = r
  · subst j
    apply le_antisymm
    · apply le_update_iff.mpr
      intro k hk
      have hle := mul_le_mul_of_nonneg_left
        (update_le (w := fun t => w t / s) (V := V) hk) hs.le
      rwa [mul_add, mul_div_cancel₀ _ hs.ne'] at hle
    · obtain ⟨k, hk, eq⟩ := update_attained (fun t => w t / s) V r
      rw [eq, mul_add, mul_div_cancel₀ _ hs.ne']
      exact update_le hk
  · rw [update_other h, update_other h]

/-- Apply the ordered subsolution at normalized weights. Scaling both the
potential and the denominators leaves the speed unchanged. -/
theorem speed_lower (sub : OrderedSub) (w : Work) (hw : ∀ i, 0 < w i)
    (P : Potential w) : 1 - 1 / Real.exp 1 ≤ P.speed := by
  obtain ⟨a, b, c, hab, hac, hbc, hab', hbc'⟩ := sorted_sites w
  let s := w c
  have hs : 0 < s := hw c
  let u : Work := fun j => w j / s
  have hu (j : Fin 3) : 0 < u j := div_pos (hw j) hs
  have hsub := sub u hu a b c hab hac hbc (div_le_div_of_nonneg_right hab' hs.le)
    (div_le_div_of_nonneg_right hbc' hs.le) (div_self hs.ne')
  let scaled : Work → Work := fun V j => s * V j
  have ha (V : Work) (hV : Admissible u V) : Admissible w (scaled V) := by
    intro i j
    have h := mul_le_mul_of_nonneg_left (hV i j) hs.le
    unfold u at h
    rwa [mul_add, mul_div_cancel₀ _ hs.ne'] at h
  let M := ∑ j, w j
  apply hsub.compare hu (fun V => P.H (scaled V) / s) (M / s)
  · intro V hV
    rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne', mul_comm (V 0)]
    let x := s * V 0 - M
    have hmin : (fun j => (0 : Work) j + x) ≤ scaled V := by
      intro j
      have hm : w j ≤ M :=
        Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j)
      change 0 + (scaled V 0 - M) ≤ scaled V j
      linarith [ha V hV j 0]
    have h := P.mono hmin
    rwa [P.shift, P.zero, zero_add] at h
  · intro V hV
    rw [← P.balance _ (ha V hV)]
    apply Finset.sum_congr rfl
    intro r _
    unfold scaled u
    rw [scale_update w V hs, div_sub_div_same, div_div_div_cancel_right₀ hs.ne']

end TwoServer
