module

public import Proofs.Lower
public import Proofs.Potential

@[expose] public section

/-! Sharpness on isosceles triangles. The equal short legs make the balance
equation a single recurrence. Solving it yields a closed formula for the
speed on each member of the family. -/

noncomputable section
namespace TwoServer

namespace Isosceles

def vec (x y z : ℝ) : Work := ![x,y,z]

def weights (n : ℕ) : Work := vec 1 1 n

theorem positive {n : ℕ} (hn : 0 < n) : ∀ i, 0 < weights n i := by
  intro i
  fin_cases i <;> simp [weights, vec, hn]

variable {n : ℕ} (P : Potential (weights n))

private theorem upd₀ (x y z : ℝ) :
    update (weights n) 0 (vec x y z) = vec (min (y+1) (z+n)) y z := by
  have he : Finset.univ.erase (0 : Fin 3) = {1,2} := by decide
  ext i
  fin_cases i <;> simp [update, he, weights, vec]

private theorem upd₁ (x y z : ℝ) :
    update (weights n) 1 (vec x y z) = vec x (min (x+1) (z+n)) z := by
  have he : Finset.univ.erase (1 : Fin 3) = {0,2} := by decide
  ext i
  fin_cases i <;> simp [update, he, weights, vec]

private theorem upd₂ (x y z : ℝ) :
    update (weights n) 2 (vec x y z) = vec x y (min (x+1) (y+1)) := by
  have he : Finset.univ.erase (2 : Fin 3) = {0,1} := by decide
  ext i
  fin_cases i <;> simp [update, he, weights, vec]

private theorem raw (x y z : ℝ) (hxy : x ≤ y + 1) (hyx : y ≤ x + 1)
    (hxz : x ≤ z + n) (hyz : y ≤ z + n) (hzx : z ≤ x + 1) (hzy : z ≤ y + 1) :
    (P.H (vec (min (y+1) (z+n)) y z) - P.H (vec x y z)) +
    (P.H (vec x (min (x+1) (z+n)) z) - P.H (vec x y z)) +
    (P.H (vec x y (min (x+1) (y+1))) - P.H (vec x y z)) / n = P.speed := by
  have hv : Admissible (weights n) (vec x y z) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [weights, vec] <;> linarith
  have hb := P.balance _ hv
  rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide] at hb
  simp [upd₀, upd₁, upd₂] at hb
  simpa [weights, vec, add_assoc] using hb

/-- Symmetrize in the two light coordinates without assuming uniqueness
of the potential. -/
private def H (x y z : ℝ) := (P.H (vec x y z) + P.H (vec y x z)) / 2

private theorem comm (x y z : ℝ) : H P x y z = H P y x z := by
  unfold H
  rw [add_comm]

private theorem shift (x y z c : ℝ) : H P (x+c) (y+c) (z+c) = H P x y z + c := by
  have sh (a b : ℝ) : P.H (vec (a+c) (b+c) (z+c)) = P.H (vec a b z) + c := by
    rw [← P.shift]
    congr 1
    ext l
    fin_cases l <;> rfl
  unfold H
  rw [sh, sh]
  ring

private theorem balance (x y z : ℝ) (hxy : x ≤ y + 1) (hyx : y ≤ x + 1)
    (hxz : x ≤ z + n) (hyz : y ≤ z + n) (hzx : z ≤ x + 1) (hzy : z ≤ y + 1) :
    (H P (min (y+1) (z+n)) y z - H P x y z) +
    (H P x (min (x+1) (z+n)) z - H P x y z) +
    (H P x y (min (x+1) (y+1)) - H P x y z) / n = P.speed := by
  have a := raw P x y z hxy hyx hxz hyz hzx hzy
  have b := raw P y x z hyx hxy hyz hxz hzy hzx
  rw [min_comm (y+1) (x+1)] at b
  unfold H
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b]

private def B := H P 0 1 1
private def F (m : ℕ) := H P m (min ((m : ℝ)+1) n) 0

private theorem initial (hn : 0 < n) : F P 0 = B P + P.speed - 1 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := balance P 0 1 1 (by norm_num) (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num)
  have hs := shift P 1 0 0 1
  rw [comm P 1 0 0, zero_add] at hs
  rw [min_eq_left (by linarith : (1 : ℝ) + 1 ≤ 1+n),
    min_eq_left (by linarith : (0 : ℝ) + 1 ≤ 1+n),
    min_eq_left (by linarith : (0 : ℝ) + 1 ≤ 1+1),
    hs, zero_add, sub_self, zero_div] at hb
  unfold F B
  rw [Nat.cast_zero, zero_add, min_eq_left h]
  linarith

private theorem final_state (hn : 0 < n) :
    F P n = B P - P.speed/2 + n*(1-P.speed) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd := balance P 0 0 1 (by norm_num) (by norm_num) (by linarith)
    (by linarith) (by norm_num) (by norm_num)
  simp only [zero_add, min_self, min_eq_left (by linarith : (1 : ℝ) ≤ 1+n),
    comm P 1 0 1, sub_self, zero_div] at hd
  have hc := balance P n n 0 (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [zero_add, min_eq_right (by linarith : (n:ℝ) ≤ n+1), min_self,
    sub_self, zero_add] at hc
  rw [div_eq_iff (by positivity : (n:ℝ) ≠ 0)] at hc
  have hs := shift P 0 0 1 n
  rw [zero_add, add_comm 1] at hs
  unfold F B
  rw [min_eq_right (by linarith : (n:ℝ) ≤ n+1)]
  linarith only [hc, hd, hs]

private theorem recurrence {m : ℕ} (hm : m < n) :
    F P (m+1) = F P m + P.speed + (F P m - B P - m) / n := by
  have h : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hb := balance P m (m+1) 0 (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by positivity)
  rw [zero_add, min_eq_left h,
    min_eq_left (by linarith : (m:ℝ) + 1 ≤ m+1+1),
    comm P (min ((m:ℝ)+1+1) n)] at hb
  have hs := shift P 0 1 1 m
  rw [zero_add, add_comm 1] at hs
  rw [hs] at hb
  unfold F B
  rw [Nat.cast_add, Nat.cast_one, min_eq_left h]
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

private theorem solved (hn : 0 < n) (m : ℕ) (hm : m ≤ n) :
    F P m = B P + m - (1-P.speed)*(((n : ℝ)+1)*(1+1/(n:ℝ))^m-n) := by
  induction m with
  | zero => rw [initial P hn, pow_zero, Nat.cast_zero]; ring
  | succ m ih =>
    rw [recurrence P hm, ih (by omega), Nat.cast_succ, pow_succ]
    have h : (0 : ℝ) < n := by positivity
    field_simp
    ring

/-- Exact speed identity for the positive integral isosceles family. -/
theorem speed (hn : 0 < n) :
    (1 - P.speed) * (2*((n : ℝ)+1)*(1 + 1/(n : ℝ))^n + 1) = 2*n + 1 := by
  linarith only [solved P hn n le_rfl, final_state P hn]

end Isosceles

/-- A strictly positive star witnessing failure of the speed criterion. -/
theorem slowStar (R : ℝ) (hR : 1 ≤ R) (hlt : R < Real.exp 1 / (Real.exp 1 - 1)) :
    ∃ w : Work, (∀ i, 0 < w i) ∧ ∃ P : Potential w, R * P.speed < 1 := by
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hr := (lt_div_iff₀ he).mp hlt
  have hg : 0 < R - (R - 1) * Real.exp 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((R-1) * (2*Real.exp 1 + 1) + 1) / (2 * (R - (R - 1)*Real.exp 1)))
  rw [div_lt_iff₀ (by positivity : 0 < 2 * (R - (R - 1)*Real.exp 1))] at hn
  have hR' := sub_nonneg.mpr hR
  have hn' : 0 < n := by
    by_contra! h
    rw [show n = 0 by omega, Nat.cast_zero, zero_mul] at hn
    exact (not_lt_of_ge (by positivity)) hn
  have hw := Isosceles.positive hn'
  obtain ⟨P⟩ := existsPotential _ hw
  refine ⟨Isosceles.weights n, hw, P, ?_⟩
  by_contra! hlow
  have hp : (1 + 1 / (n:ℝ)) ^ n ≤ Real.exp 1 := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (n:ℝ) + 1)
      (Real.add_one_le_exp (1 / (n:ℝ))) n
    rwa [add_comm, ← Real.exp_natCast_mul, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hh
  let a := 2*((n : ℝ)+1)*(1+1/(n : ℝ))^n+1
  have hpos : 0 < a := by unfold a; positivity
  have h1 : R * (2*(n:ℝ)+1) ≤ (R-1) * a := by
    rw [← Isosceles.speed P hn', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hlow]) hpos.le
  have h2 : a ≤ 2*((n:ℝ)+1)*Real.exp 1+1 :=
    add_le_add_left (mul_le_mul_of_nonneg_left hp (by positivity)) 1
  linarith only [hn, hR, h1.trans (mul_le_mul_of_nonneg_left h2 hR')]

/-- Any strictly smaller ratio fails on a positive-weight instance, for
every initial hole and every additive constant. -/
theorem sharp (R : ℝ) (hR : 1 ≤ R) (hlt : R < Real.exp 1 / (Real.exp 1 - 1)) :
    ∃ w : Work, (∀ i, 0 < w i) ∧ ∀ i B, ¬ Online.Feasible w R i B := by
  obtain ⟨w, hw, P, hP⟩ := slowStar R hR hlt
  refine ⟨w, hw, ?_⟩
  intro i B hf
  exact not_le.mpr hP (P.necessary hw (by linarith : 0 ≤ R) hf)

end TwoServer
