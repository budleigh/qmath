module

public import Proofs.Ready
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Six one-dimensional charts for a subsolution.
On chart (k, j), the coordinates of the work vector are M - w k, M - t,
and M at k, j, and the third site i. Only the endpoints can have more
than one chart. -/

noncomputable section

namespace TwoServer

structure Charts (w : Work) where
  L : Fin 3 → Fin 3 → ℝ → ℝ
  base : ∀ k j i, k ≠ j → k ≠ i → j ≠ i → L k j 0 = L k i 0
  tip : ∀ k j, k ≠ j → L k j (w j) = L j k (w k)
  nonneg : ∀ k j, k ≠ j → ∀ t, 0 ≤ t → t ≤ w j → 0 ≤ L k j t
  step : ∀ k j i, k ≠ j → k ≠ i → j ≠ i → ∀ t, 0 ≤ t → t ≤ w j →
    Real.exp 1 - 1 ≤ (L k j t - L k j 0) / w j +
      (Real.exp 1 * min (w i) (w j - t) + L k j t -
        (if w i ≤ w j - t then L i j (t + w i) else L j i (w j - t))) / w k

namespace Charts

variable {w V : Work}

private theorem third : ∀ k i : Fin 3, k ≠ i → ∃ j, k ≠ j ∧ j ≠ i := by decide

private theorem classify : ∀ k j i r : Fin 3, k ≠ j → k ≠ i → j ≠ i →
    r = k ∨ r = j ∨ r = i := by decide

private structure Rep (w V : Work) where
  k : Fin 3
  j : Fin 3
  i : Fin 3
  kj : k ≠ j
  ki : k ≠ i
  ji : j ≠ i
  M : ℝ
  t : ℝ
  lo : 0 ≤ t
  hi : t ≤ w j
  vk : V k = M - w k
  vj : V j = M - t
  vi : V i = M

private theorem represented (hw : ∀ l, 0 < w l) (h : Ready w V) :
    Nonempty (Rep w V) := by
  obtain ⟨ad, k, i, eq⟩ := h
  have hki : k ≠ i := by
    rintro rfl
    linarith [hw k]
  obtain ⟨j, hkj, hji⟩ := third k i hki
  exact ⟨⟨k, j, i, hkj, hki, hji, V i, V i - V j,
    by linarith [ad k j], by linarith [ad j i], by linarith, by ring, rfl⟩⟩

private theorem Rep.cases (R : Rep w V) (l : Fin 3) :
    l = R.k ∨ l = R.j ∨ l = R.i :=
  classify R.k R.j R.i l R.kj R.ki R.ji

private theorem Rep.bound (R : Rep w V) (hw : ∀ l, 0 < w l) (l : Fin 3) :
    V l ≤ R.M ∧ R.M ≤ V l + w l := by
  rcases R.cases l with rfl | rfl | rfl
  · rw [R.vk]
    constructor <;> linarith [hw R.k]
  · rw [R.vj]
    constructor <;> linarith [R.lo, R.hi]
  · rw [R.vi]
    exact ⟨le_rfl, le_add_of_nonneg_right (hw _).le⟩

private theorem same_height (R S : Rep w V) (hw : ∀ l, 0 < w l) :
    R.M = S.M := by
  apply le_antisymm
  · rw [← R.vi]
    exact (S.bound hw R.i).1
  · rw [← S.vi]
    exact (R.bound hw S.i).1

private theorem same_value (C : Charts w) (hw : ∀ l, 0 < w l) (R S : Rep w V) :
    C.L R.k R.j R.t = C.L S.k S.j S.t := by
  have hM := same_height R S hw
  by_cases hk : R.k = S.k
  · by_cases hj : R.j = S.j
    · have hjv := congrArg V hj
      rw [R.vj, S.vj] at hjv
      rw [hk, hj, show R.t = S.t by linarith]
    · have rji : R.j = S.i := ((S.cases R.j).resolve_left
        (hk ▸ R.kj.symm)).resolve_left hj
      have sji : S.j = R.i := ((R.cases S.j).resolve_left
        (hk.symm ▸ S.kj.symm)).resolve_left (Ne.symm hj)
      have rj := congrArg V rji
      have sj := congrArg V sji
      rw [R.vj, S.vi] at rj
      rw [S.vj, R.vi] at sj
      rw [show R.t = 0 by linarith, show S.t = 0 by linarith, C.base _ _ _ R.kj R.ki R.ji,
        hk, ← sji]
  · have rkj : R.k = S.j := by
      apply ((S.cases R.k).resolve_left hk).resolve_right
      intro h
      have eq := congrArg V h
      rw [R.vk, S.vi] at eq
      linarith [hw R.k]
    have skj : S.k = R.j := by
      apply ((R.cases S.k).resolve_left (Ne.symm hk)).resolve_right
      intro h
      have eq := congrArg V h
      rw [S.vk, R.vi] at eq
      linarith [hw S.k]
    have rk := congrArg V rkj
    have sk := congrArg V skj
    rw [R.vk, S.vj] at rk
    rw [S.vk, R.vj] at sk
    rw [show R.t = w R.j by rw [← skj]; linarith,
      show S.t = w S.j by rw [← rkj]; linarith,
      C.tip _ _ R.kj, rkj, skj]

/-- Choose any chart of a representable vector. The next lemma shows the
choice cannot affect the resulting value. -/
private def eval (C : Charts w) (V : Work) : ℝ := by
  classical
  exact if hr : Nonempty (Rep w V) then
    let R := Classical.choice hr
    R.M - C.L R.k R.j R.t / Real.exp 1
  else 0

private theorem value (C : Charts w) (hw : ∀ l, 0 < w l) (R : Rep w V) :
    C.eval V = R.M - C.L R.k R.j R.t / Real.exp 1 := by
  have hr : Nonempty (Rep w V) := ⟨R⟩
  simp only [eval, dite_eq_left hr, same_height (Classical.choice hr) R hw,
    C.same_value hw (Classical.choice hr) R]

private theorem Rep.sum (R : Rep w V) (f : Fin 3 → ℝ) :
    ∑ l, f l = f R.k + f R.j + f R.i := by
  have eq : Finset.univ = ({R.k, R.j, R.i} : Finset (Fin 3)) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact R.cases l
  rw [eq]
  simp [R.kj, R.ki, R.ji, add_assoc]

private theorem Rep.reset (R : Rep w V) (hw : ∀ l, 0 < w l)
    {r : Fin 3} (hkr : R.k ≠ r) : update w r V r = R.M := by
  apply le_antisymm
  · exact (update_le hkr).trans (by rw [R.vk]; linarith)
  · exact le_update_iff.mpr fun l _ => (R.bound hw l).2

private theorem Rep.hit (R : Rep w V) (hw : ∀ l, 0 < w l) : update w R.i V = V := by
  ext l
  by_cases h : l = R.i
  · subst l
    rw [R.reset hw R.ki, R.vi]
  · exact update_other h

private theorem middle (C : Charts w) (hw : ∀ l, 0 < w l) (R : Rep w V) :
    C.eval (update w R.j V) = R.M - C.L R.k R.j 0 / Real.exp 1 := by
  exact C.value hw (V := update w R.j V)
    ⟨R.k, R.j, R.i, R.kj, R.ki, R.ji, R.M, 0, le_rfl, (hw _).le,
     by rw [update_other R.kj, R.vk], by rw [R.reset hw R.kj, sub_zero],
     by rw [update_other R.ji.symm, R.vi]⟩

private theorem Rep.new_max (R : Rep w V) :
    update w R.k V R.k = R.M + min (w R.i) (w R.j - R.t) := by
  apply le_antisymm
  · rw [← min_add_add_left]
    apply le_min
    · exact (update_le R.ki.symm).trans (by rw [R.vi])
    · exact (update_le R.kj.symm).trans (by rw [R.vj]; linarith)
  · apply le_update_iff.mpr
    intro l hl
    rcases (R.cases l).resolve_left hl with rfl | rfl
    · rw [R.vj]
      linarith only [min_le_right (w R.i) (w R.j - R.t)]
    · rw [R.vi]
      exact add_le_add_right (min_le_left _ _) _

private theorem head (C : Charts w) (hw : ∀ l, 0 < w l) (R : Rep w V) :
    C.eval (update w R.k V) = R.M + min (w R.i) (w R.j - R.t) -
      (if w R.i ≤ w R.j - R.t then C.L R.i R.j (R.t + w R.i)
       else C.L R.j R.i (w R.j - R.t)) / Real.exp 1 := by
  by_cases h : w R.i ≤ w R.j - R.t
  · rw [ite_eq_left h, min_eq_left h]
    exact C.value hw (V := update w R.k V)
      ⟨R.i, R.j, R.k, R.ji.symm, R.ki.symm, R.kj.symm, R.M + w R.i, R.t + w R.i,
       add_nonneg R.lo (hw _).le, by linarith,
       by rw [update_other R.ki.symm, R.vi, add_sub_cancel_right],
       by rw [update_other R.kj.symm, R.vj]; ring,
       by rw [R.new_max, min_eq_left h]⟩
  · rw [ite_eq_right h, min_eq_right (le_of_not_ge h)]
    exact C.value hw (V := update w R.k V)
      ⟨R.j, R.i, R.k, R.ji, R.kj.symm, R.ki.symm, R.M + (w R.j - R.t), w R.j - R.t,
       sub_nonneg.mpr R.hi, le_of_not_ge h,
       by rw [update_other R.kj.symm, R.vj]; ring,
       by rw [update_other R.ki.symm, R.vi, add_sub_cancel_right],
       by rw [R.new_max, min_eq_right (le_of_not_ge h)]⟩

theorem hasSub (C : Charts w) (hw : ∀ i, 0 < w i) : HasSub w := by
  refine ⟨C.eval, w 0, ?_, ?_⟩
  · intro V h
    obtain ⟨R⟩ := represented hw h
    rw [C.value hw R]
    exact (sub_le_self _ (div_nonneg (C.nonneg _ _ R.kj R.t R.lo R.hi)
      (Real.exp_pos 1).le)).trans (R.bound hw 0).2
  · intro V h
    obtain ⟨R⟩ := represented hw h
    rw [R.sum, C.head hw R, C.middle hw R, R.hit hw, C.value hw R, sub_self,
      zero_div, add_zero]
    have hstep := C.step _ _ _ R.kj R.ki R.ji R.t R.lo R.hi
    have hi := hw R.k
    have hj := hw R.j
    have he := Real.exp_pos 1
    field_simp at hstep ⊢
    linarith only [hstep]

end Charts
end TwoServer
