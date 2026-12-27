module

public import Proofs.Chart
public import Proofs.Ramp
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Three formulas according to the position of a distinguished site of
weight one. The other two weights may equal each other or one. -/

noncomputable section
namespace TwoServer
namespace Ramp

local notation "E" => Real.exp 1
local notation "C" => (Real.exp 1 - 1)

def lightLight (k j t : ℝ) := C * k + C * j * t / (k+j)
def heavyLight (j i t : ℝ) := C + bonus j i + elbow j i t
def lightHeavy (r : Ramp) (k i t : ℝ) := C * k + r.h i k t

private theorem bonus_comm (i k : ℝ) : bonus i k = bonus k i := by
  unfold bonus
  rw [min_comm, add_comm i k]
  ring

private theorem elbow_zero (j i : ℝ) : elbow j i 0 = 0 := by
  have hz : 0 - max 0 (j - i) ≤ 0 := sub_nonpos.mpr (le_max_left _ _)
  unfold elbow
  rw [max_eq_left hz]
  simp

private theorem elbow_tip {j i : ℝ} (hj : 0 < j) (hi : 0 < i) :
    elbow j i j = j / (1+j) * (C * j - bonus j i) := by
  have h : max 0 (j - i) = j - min j i := by
    simpa using max_sub_sub_left j j i
  unfold elbow bonus
  rw [h, sub_sub_cancel, max_eq_right (le_min hj.le hi.le)]
  field_simp
  ring

private theorem lightLight_base (k j : ℝ) : lightLight k j 0 = C * k := by
  simp [lightLight]

private theorem heavyLight_base (j i : ℝ) : heavyLight j i 0 = C + bonus j i := by
  simp [heavyLight, elbow_zero]

private theorem lightLight_tip {k j : ℝ} (hk : 0 < k) (hj : 0 < j) :
    lightLight k j j = lightLight j k k := by
  unfold lightLight
  rw [add_comm j k]
  field_simp
  ring

private theorem heavyLight_tip (r : Ramp) {j i : ℝ}
    (hj : 0 < j) (hi : 0 < i) (hj' : j ≤ 1) (hi' : i ≤ 1) :
    heavyLight j i j = r.lightHeavy j i 1 := by
  unfold heavyLight lightHeavy
  rw [elbow_tip hj hi, r.one i j hi hj hi' hj', bonus_comm i j]
  field_simp
  ring

private theorem heavyLight_nonneg (r : Ramp) {j i : ℝ}
    (hj : 0 < j) (hi : 0 < i) (hj' : j ≤ 1) (hi' : i ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ heavyLight j i t := by
  unfold heavyLight
  apply add_nonneg
  · have h := mul_nonneg (show 0 ≤ 1 + i by positivity)
      (r.nonneg j i hj hi hj' hi' 1 zero_le_one le_rfl)
    rwa [r.one j i hj hi hj' hi', mul_div_cancel₀ _ (by positivity)] at h
  · have hc : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    unfold elbow
    exact mul_nonneg (by positivity) (add_nonneg (by positivity) (le_max_left _ _))

private theorem step_of_le {k j d L L₀ L' : ℝ} (hk : 0 < k)
    (aux : L' ≤ E * d + (L - C * k + (L - L₀) / j * k)) :
    C ≤ (L - L₀) / j + (E * d + L - L') / k := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hk]
  linarith

private theorem step_lightLight (r : Ramp) {k j t : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hk' : k ≤ 1) (hj' : j ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ j) :
    C ≤ (lightLight k j t - lightLight k j 0) / j +
      (E * min 1 (j - t) + lightLight k j t -
        (if 1 ≤ j - t then heavyLight j k (t + 1) else r.lightHeavy j k (j - t))) / k := by
  have hd : j - t ≤ 1 := by linarith
  have out : (if 1 ≤ j - t then heavyLight j k (t + 1) else r.lightHeavy j k (j - t)) =
      r.lightHeavy j k (j - t) := by
    split
    · rw [show t+1 = j by linarith, show j-t = 1 by linarith,
        heavyLight_tip r hj hk hj' hk']
    · rfl
  have gain : lightLight k j t - C * k + (lightLight k j t - lightLight k j 0) / j * k =
      C * t := by
    rw [lightLight_base]
    unfold lightLight
    field_simp
    ring
  apply step_of_le hk
  rw [out, gain, min_eq_right hd]
  unfold lightHeavy
  linarith only [r.first k j hk hj hk' hj' (j-t) (sub_nonneg.mpr ht') (by linarith)]

private theorem step_lightHeavy (r : Ramp) {k i t : ℝ}
    (hk : 0 < k) (hi : 0 < i) (hk' : k ≤ 1) (hi' : i ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    C ≤ (r.lightHeavy k i t - r.lightHeavy k i 0) / 1 +
      (E * min i (1 - t) + r.lightHeavy k i t -
        (if i ≤ 1 - t then r.lightHeavy i k (t + i) else heavyLight i k (1 - t))) / k := by
  apply step_of_le hk
  unfold lightHeavy heavyLight
  rw [r.zero i k hi hk hi' hk']
  by_cases e : i ≤ 1 - t
  · rw [ite_eq_left e, min_eq_left e]
    linarith only [r.step i k hi hk hi' hk' t ht (by linarith)]
  · rw [ite_eq_right e, min_eq_right (le_of_not_ge e)]
    have h := r.terminal i k hi hk hi' hk' (1-t) (sub_nonneg.mpr ht') (le_of_not_ge e)
    rw [sub_sub_cancel] at h
    linarith only [h]

private theorem step_heavyLight {j i t : ℝ} (hj : 0 < j) (hi : 0 < i) (ht : 0 ≤ t) :
    C ≤ (heavyLight j i t - heavyLight j i 0) / j +
      (E * min i (j - t) + heavyLight j i t -
        (if i ≤ j - t then lightLight i j (t + i) else lightLight j i (j - t))) / 1 := by
  have gain : heavyLight j i t - C * 1 + (heavyLight j i t - heavyLight j i 0) / j * 1 =
      bonus j i + C * j * t / (j+i) + max 0 (t - max 0 (j-i)) := by
    rw [heavyLight_base]
    unfold heavyLight elbow
    field_simp
    ring
  apply step_of_le zero_lt_one
  rw [gain]
  unfold bonus lightLight
  by_cases e : i ≤ j - t
  · have hji : i ≤ j := by linarith
    rw [ite_eq_left e, min_eq_left e, min_eq_right hji,
      max_eq_right (sub_nonneg.mpr hji), max_eq_left (show t-(j-i) ≤ 0 by linarith),
      add_comm i j]
    apply le_of_eq
    field_simp
    ring
  · have h : max 0 (j-i) = j - min j i := by simpa using max_sub_sub_left j j i
    have he : 0 ≤ t - max 0 (j-i) := sub_nonneg.mpr (max_le ht (by linarith))
    rw [ite_eq_right e, min_eq_right (le_of_not_ge e), max_eq_right he, h]
    apply le_of_eq
    field_simp
    ring

-- For two distinct sites in Fin 3 the third is the negative of their sum.
private theorem third :
    ∀ k j i : Fin 3, k ≠ j → k ≠ i → j ≠ i → -(k+j) = i := by decide

private theorem cases3 :
    ∀ k j i c : Fin 3, k ≠ j → k ≠ i → j ≠ i → k = c ∨ j = c ∨ i = c := by decide

def fee (r : Ramp) (w : Work) (c k j : Fin 3) (t : ℝ) : ℝ :=
  if k = c then heavyLight (w j) (w (-(k+j))) t
  else if j = c then r.lightHeavy (w k) (w (-(k+j))) t
  else lightLight (w k) (w j) t

/-- Which formula applies is determined by the location of c, including
in ties for the heaviest weight. -/
def charts (r : Ramp) (w : Work) (c : Fin 3)
    (hw : ∀ i, 0 < w i) (hle : ∀ i, w i ≤ 1) (hc : w c = 1) : Charts w where
  L := r.fee w c
  base := by
    intro k j i kj ki ji
    by_cases hk : k = c
    · simp only [fee, ite_eq_left hk, heavyLight_base, third k j i kj ki ji,
        third k i j ki kj ji.symm, bonus_comm (w j) (w i)]
    · simp only [fee, ite_eq_right hk]
      split_ifs <;> simp [lightLight_base, lightHeavy, r.zero _ _ (hw _) (hw _) (hle _) (hle _)]
  tip := by
    intro k j kj
    by_cases hk : k = c
    · subst c
      simpa [fee, kj.symm, hc, add_comm j k] using
        heavyLight_tip r (hw j) (hw (-(k+j))) (hle j) (hle _)
    by_cases hj : j = c
    · subst c
      simpa [fee, kj, hc, add_comm j k] using
        (heavyLight_tip r (hw k) (hw (-(k+j))) (hle k) (hle _)).symm
    · simpa [fee, hk, hj] using lightLight_tip (hw k) (hw j)
  nonneg := by
    intro k j _ t ht ht'
    have hk := hw k
    have hj := hw j
    have hC : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp zero_le_one)
    unfold fee
    split
    · exact heavyLight_nonneg r hj (hw _) (hle j) (hle _) ht
    split
    · exact add_nonneg (mul_nonneg hC hk.le)
        (r.nonneg _ _ (hw _) hk (hle _) (hle k) t ht (ht'.trans (hle j)))
    · unfold lightLight
      positivity
  step := by
    intro k j i kj ki ji t ht ht'
    rcases cases3 k j i c kj ki ji with hk | hj | hi
    · subst c
      simpa only [fee, ↓reduceIte, ite_eq_right kj.symm, ite_eq_right ki.symm,
        third k j i kj ki ji, hc] using step_heavyLight (hw j) (hw i) ht
    · subst c
      rw [hc] at ht'
      simpa only [fee, ↓reduceIte, ite_eq_right kj, ite_eq_right ji.symm,
        third k j i kj ki ji, third i j k ji.symm ki.symm kj.symm,
        third j i k ji kj.symm ki.symm, hc] using
        step_lightHeavy r (hw k) (hw i) (hle k) (hle i) ht ht'
    · subst c
      simpa only [fee, ↓reduceIte, ite_eq_right ki, ite_eq_right ji,
        third i j k ji.symm ki.symm kj.symm, third j i k ji kj.symm ki.symm, hc] using
        step_lightLight r (hw k) (hw j) (hle k) (hle j) ht ht'

end Ramp

theorem ordered_from_ramp (r : Ramp) : OrderedSub := by
  intro w hw a b c ab ac bc hab hbc hc
  have hle (k : Fin 3) : w k ≤ 1 := by
    rcases Ramp.cases3 a b c k ab ac bc with h | h | h
    · rw [← h]; exact hab.trans (hbc.trans hc.le)
    · rw [← h]; exact hbc.trans hc.le
    · rw [← h]; exact hc.le
  exact (r.charts w c hw hle hc).hasSub hw

end TwoServer
