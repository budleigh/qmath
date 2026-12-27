module

public import Proofs.Terminal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The alternating ramp

In one period of length i + k, the slope changes once, at k. The next
period multiplies both slopes by (1+i)(1+k). At the right endpoint t=1
we lower the value to agree with the formula at simultaneous saturation.
-/

noncomputable section
namespace TwoServer
namespace Alternation

def full (i k t : ℝ) : ℝ :=
  let m := ⌊t / (i+k)⌋₊
  rawRamp i k m (t - (m : ℝ) * (i+k))

def adjusted (i k t : ℝ) : ℝ :=
  if t = 1 then (Real.exp 1 - 1 + bonus i k) / (1+k) else full i k t

variable {i k t : ℝ}

theorem represent (hi : 0 < i) (hk : 0 < k) (ht : 0 ≤ t) :
    ∃ (m : ℕ) (z : ℝ), 0 ≤ z ∧ z < i+k ∧ t = (m : ℝ)*(i+k) + z ∧
      full i k t = rawRamp i k m z := by
  have hp := add_pos hi hk
  let m := ⌊t / (i+k)⌋₊
  have hl := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht hp.le))
  have hu := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t / (i+k)))
  refine ⟨m, t - (m : ℝ)*(i+k), sub_nonneg.mpr hl, ?_, ?_, rfl⟩
  · dsimp [m]
    linarith
  · ring

theorem full_eq (hi : 0 < i) (hk : 0 < k) (ht : 0 ≤ t)
    (m : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < i+k) (he : t = (m : ℝ)*(i+k) + z) :
    full i k t = rawRamp i k m z := by
  have hp := add_pos hi hk
  have hf : ⌊t / (i+k)⌋₊ = m := by
    rw [Nat.floor_eq_iff (div_nonneg ht hp.le), le_div_iff₀ hp, div_lt_iff₀ hp]
    constructor <;> linarith
  unfold full
  rw [hf]
  dsimp
  rw [show t - (m : ℝ)*(i+k) = z by linarith]

theorem first (hi : 0 < i) (hk : 0 < k) (ht : 0 ≤ t) (hu : t ≤ k) :
    full i k t = t := by
  rw [full_eq hi hk ht 0 ht (by linarith) (by simp)]
  simp [rawRamp, max_eq_left (sub_nonpos.mpr hu)]

theorem nonneg (hi : 0 < i) (hk : 0 < k) (ht : 0 ≤ t) :
    0 ≤ full i k t := by
  obtain ⟨m, z, hz, _, _, hf⟩ := represent hi hk ht
  have hd : 1 ≤ (1+i)*(1+k) := by nlinarith
  have hp : 0 ≤ ((1+i)*(1+k))^m - 1 := sub_nonneg.mpr (one_le_pow₀ hd)
  rw [hf, rawRamp]
  positivity

-- The two cases distinguish whether adding i crosses a period boundary.
theorem step (hi : 0 < i) (hk : 0 < k) (ht : 0 ≤ t) :
    full k i (t+i) = i + (1+k) * full i k t := by
  obtain ⟨m,z,hz,hu,he,hf⟩ := represent hi hk ht
  rw [hf]
  have hp : 0 < i+k+i*k := by positivity
  have hd : k+i+k*i = i+k+i*k := by ring
  by_cases h : z < k
  · rw [full_eq hk hi (by positivity) m (show 0 ≤ z+i by positivity)
      (by linarith) (by linarith)]
    unfold rawRamp
    rw [max_eq_left (show z-k ≤ 0 by linarith), max_eq_right (show 0 ≤ z+i-i by linarith),
      hd, mul_comm (1+k) (1+i)]
    field_simp
    ring
  · rw [full_eq hk hi (by positivity) (m+1) (show 0 ≤ z-k by linarith)
      (by linarith) (by push_cast; linarith)]
    unfold rawRamp
    rw [max_eq_right (show 0 ≤ z-k by linarith), max_eq_left (show z-k-i ≤ 0 by linarith),
      hd, mul_comm (1+k) (1+i), pow_succ]
    field_simp
    ring

theorem lower_endpoint (bound : TerminalBound)
    (hi : 0 < i) (hk : 0 < k) (hi' : i ≤ 1) (hk' : k ≤ 1) (t : ℝ) :
    adjusted i k t ≤ full i k t := by
  unfold adjusted
  split
  next h =>
    subst t
    obtain ⟨m,z,hz,hu,he,hf⟩ := represent hi hk (show (0:ℝ) ≤ 1 by norm_num)
    have h := bound i k hi hk hi' hk' 0 le_rfl hi.le m z hz hu.le (by simpa using he)
    have he0 : elbow i k 0 = 0 := by
      simp only [elbow, mul_zero, zero_div, zero_add, zero_sub]
      rw [max_eq_left (neg_nonpos.mpr (le_max_left _ _)), mul_zero]
    rw [he0, mul_zero, add_zero, add_zero] at h
    rw [hf, div_le_iff₀ (by positivity : 0 < 1+k), mul_comm]
    exact h
  next => exact le_rfl

theorem adjusted_nonneg (hi : 0 < i) (hk : 0 < k) (hi' : i ≤ 1) (ht : 0 ≤ t) :
    0 ≤ adjusted i k t := by
  unfold adjusted
  split
  next =>
    have he : 1 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
    have hprod : 0 ≤ (Real.exp 1 - 1)*i*k/(i+k) := by
      exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hi.le) hk.le) (by positivity)
    apply div_nonneg _ (by positivity)
    unfold bonus
    linarith [min_le_left i k]
  next => exact nonneg hi hk ht

theorem terminal (bound : TerminalBound)
    (hi : 0 < i) (hk : 0 < k) (hi' : i ≤ 1) (hk' : k ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ i) :
    Real.exp 1 - 1 + bonus i k + elbow i k s ≤
      (1+k) * adjusted i k (1-s) + Real.exp 1 * s := by
  unfold adjusted
  split
  next h =>
    have he0 : elbow i k 0 = 0 := by
      simp only [elbow, mul_zero, zero_div, zero_add, zero_sub]
      rw [max_eq_left (neg_nonpos.mpr (le_max_left _ _)), mul_zero]
    rw [show s = 0 by linarith, he0, mul_zero, add_zero, add_zero,
      mul_div_cancel₀ _ (by positivity : 1+k ≠ 0)]
  next =>
    obtain ⟨m,z,hz,hu,he,hf⟩ := represent hi hk (show 0 ≤ 1-s by linarith)
    rw [hf]
    exact bound i k hi hk hi' hk' s hs hs' m z hz hu.le he

end Alternation

open Alternation

def buildRamp (bound : TerminalBound) : Ramp where
  h := adjusted
  zero := by
    intro i k hi hk _ _
    rw [adjusted, ite_eq_right zero_ne_one]
    exact first hi hk le_rfl hk.le
  one := by intros; simp [adjusted]
  nonneg := fun _ _ hi hk hi' _ _ ht _ => adjusted_nonneg hi hk hi' ht
  first := fun _ _ hi hk hi' hk' _ ht hu =>
    (lower_endpoint bound hi hk hi' hk' _).trans (first hi hk ht hu).le
  step := by
    intro i k hi hk hi' hk' t ht hu
    apply (lower_endpoint bound hk hi hk' hi' _).trans
    rw [step hi hk ht, adjusted, ite_eq_right (show t ≠ 1 by linarith)]
  terminal := fun _ _ hi hk hi' hk' _ hs hs' => terminal bound hi hk hi' hk' hs hs'

end TwoServer
