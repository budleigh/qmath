module

public import Proofs.Poly
public import Proofs.ExpBound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Reduction of the terminal inequality to homogeneous polynomial tests.
Normalize the common scale to one, choose the appropriate bend, and clear
only positive denominators. The first three periods use exact powers. -/

noncomputable section
namespace TwoServer

namespace EndTest

private def bend (side : ℕ) (i k s : ℝ) : ℝ :=
  match side with
  | 0 => i * (1+i-s)
  | 1 => k * (1+i)
  | _ => k + i * (i-s)

private theorem choose_side (i k s : ℝ) (hs : 0 ≤ s) :
    ∃ side ≤ 2, bend side i k s = (1+i) * min i k - i * max 0 (s - max 0 (i-k)) := by
  by_cases h : i ≤ k
  · refine ⟨0, by decide, ?_⟩
    rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero, max_eq_right hs]
    simp only [bend]
    ring
  rw [min_eq_right (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
  by_cases hu : s ≤ i-k
  · refine ⟨1, by decide, ?_⟩
    rw [max_eq_left (sub_nonpos.mpr hu)]
    simp only [bend]
    ring
  · refine ⟨2, by decide, ?_⟩
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hu))]
    simp only [bend]
    ring

private def offset (i k s : ℝ) (side : ℕ) : ℝ :=
  (Real.exp 1 * s - (Real.exp 1 - 1)) * (i+k) * (1+i) -
    (Real.exp 1 - 1)*i*k*(1+i) - (Real.exp 1 - 1)*i*i*s + (i+k)*bend side i k s

private theorem clear_test {i k s num den R : ℝ} {side : ℕ}
    (hi : 0 < i) (hk : 0 < k)
    (hb : bend side i k s = (1+i) * min i k - i * max 0 (s - max 0 (i-k)))
    (hd : 0 < den) (hn : num ≤ den * R)
    (ht : 0 ≤ (1+k)*num*(i+k)*(1+i) + offset i k s side * den) :
    Real.exp 1 - 1 + bonus i k + elbow i k s ≤ (1+k)*R + Real.exp 1*s := by
  have hscale : 0 < (i+k)*(1+i) := by positivity
  have hterm : (1+k)*num*(i+k)*(1+i) ≤ (1+k)*(den*R)*(i+k)*(1+i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hn (by positivity)) (by positivity)) (by positivity)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ hscale
  apply nonneg_of_mul_nonneg_left _ hd
  apply le_trans (ht.trans (add_le_add_left hterm _))
  unfold offset bonus elbow
  rw [hb]
  apply le_of_eq
  field_simp
  ring

private theorem first (i k z : ℝ) (hi : 0 < i) (hk : 0 < k) :
    i+k+i*i + (1+i)*(1+k)*(z+i*max 0 (z-k)) = rawRamp i k 1 z := by
  unfold rawRamp
  field_simp
  ring

private theorem second (i k z : ℝ) (hi : 0 < i) (hk : 0 < k) :
    (i+k+i*i)*(1+(1+i)*(1+k)) + (1+i)*(1+k)*((1+i)*(1+k))*(z+i*max 0 (z-k)) =
      rawRamp i k 2 z := by
  unfold rawRamp
  field_simp
  ring

private theorem later (i k z : ℝ) (hi : 0 < i) (hk : 0 < k) (hz : 0 ≤ z)
    (m : ℕ) (P Q : ℝ) (h : P ≤ ((1+i)*(1+k))^m * Q) :
    (i+k+i*i)*(P-Q) + P*(z+i*max 0 (z-k))*(i+k+i*k) ≤
      Q*(i+k+i*k) * rawRamp i k m z := by
  have hp : 0 ≤ (i+k+i*i)+(z+i*max 0 (z-k))*(i+k+i*k) := by positivity
  calc
    _ = _ := (show _ = ((i+k+i*i)+(z+i*max 0 (z-k))*(i+k+i*k))*P - (i+k+i*i)*Q by ring)
    _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left h hp) _
    _ = _ := by
      unfold rawRamp
      field_simp
      ring

end EndTest

open EndTest

theorem finish (cert : Poly.Certified) : TerminalBound := by
  intro i k hi hk hi' hk' s hs hs' m z hz hz' h
  have hT : (m : ℝ)*(i+k)+s+z = 1 := by linarith
  obtain ⟨side, hside, hb⟩ := choose_side i k s hs
  have hpoly (level : ℕ) (hl : level ≤ 3)
      (hm : if level = 3 then (3 : ℝ) ≤ m else (m : ℝ) = level) :=
    cert level side hl hside (Real.exp 1) m i k s z exp_bracket.1 exp_bracket.2
      hm hi.le hk.le hs hs' hz hz' (hT.symm ▸ hi') (hT.symm ▸ hk')
  by_cases h0 : m = 0
  · have ht := hpoly 0 (by decide) (by simp [h0])
    simp only [Poly.test, hT, mul_one] at ht
    apply clear_test hi hk hb zero_lt_one (num := z+i*max 0 (z-k))
    · simp [h0, rawRamp]
    · rw [mul_one]
      exact ht
  by_cases h1 : m = 1
  · have ht := hpoly 1 (by decide) (by simp [h1])
    simp only [Poly.test, hT, mul_one] at ht
    rw [h1]
    apply clear_test hi hk hb zero_lt_one (num := i+k+i*i + (1+i)*(1+k)*(z+i*max 0 (z-k)))
    · rw [one_mul]
      exact (EndTest.first i k z hi hk).le
    · rw [mul_one]
      exact ht
  by_cases h2 : m = 2
  · have ht := hpoly 2 (by decide) (by simp [h2])
    simp only [Poly.test, hT, mul_one] at ht
    rw [h2]
    apply clear_test hi hk hb zero_lt_one (num := (i+k+i*i)*(1+(1+i)*(1+k)) +
      (1+i)*(1+k)*((1+i)*(1+k))*(z+i*max 0 (z-k)))
    · rw [one_mul]
      exact (second i k z hi hk).le
    · rw [mul_one]
      exact ht
  have ht := hpoly 3 (by decide) (by simp; omega)
  have ⟨hp, hx⟩ := exp_bound i k m hi hk (by linarith)
  simp only [Poly.test, hT, one_mul, mul_one] at ht
  exact clear_test hi hk hb (mul_pos hp (by positivity : 0 < i+k+i*k))
    (later i k z hi hk hz m _ _ hx) ht

end TwoServer
