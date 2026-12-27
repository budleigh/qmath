module

public import Proofs.Coupling
public import Proofs.EpochLimit

@[expose] public section

/-! Certified marginals, including zero-leg stars. The scale is measured
at an initial configuration with a positive leg. Clamping it to 1/2 keeps
all finite truncations defined, even before the errors are small. -/

noncomputable section
namespace TwoServer.Labels

open Filter Topology

variable (s : Labels) {w : Work}

theorem radius_zero (ha : 0 < w s.a) (hb : 0 < w s.b) (hc : 0 ≤ w s.c) :
    Tendsto (s.radius w) atTop (𝓝 0) := by
  obtain ⟨hr, ht⟩ := s.rate_bounds ha hb hc
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr ht
  unfold radius err
  simpa only [mul_zero, zero_div] using
    (((h.const_mul (2 * ∑ k, w k)).const_mul 8).div_const (w s.a))

private theorem err_nonneg (hw : ∀ j, 0 < w j) (n : ℕ) : 0 ≤ s.err w n := by
  have h := (s.rate_bounds (hw s.a) (hw s.b) (hw s.c).le).1
  have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (hw j).le)
  unfold err
  positivity

private theorem gain_bound (hw : ∀ j, 0 < w j) (hab : w s.a ≤ w s.b) (P : Potential w)
    (hs : 0 < P.speed) (n : ℕ) (i : Site) (h : List Site) {j : Site} (hj : w s.a ≤ w j) :
    |s.gain w n (Potential.history w i h) j - P.policy i h j * P.speed| ≤
      s.err w n / w s.a := by
  have hv := Potential.history_admissible hw i h
  rw [gain, Potential.policy, div_mul_cancel₀ _ hs.ne', ← sub_div, abs_div, abs_of_pos (hw j)]
  exact (div_le_div_of_nonneg_right (s.difference_bound hw hab P n _ _ (hv.updated j) hv)
    (hw j).le).trans (div_le_div_of_nonneg_left (s.err_nonneg hw n) (hw s.a) hj)

theorem scale_bound (hw : ∀ j, 0 < w j) (hab : w s.a ≤ w s.b) (P : Potential w)
    (hs : 1 / 2 ≤ P.speed) (n : ℕ) :
    |s.scale w n - P.speed| ≤ s.err w n / w s.a := by
  have hsp : 0 < P.speed := lt_of_lt_of_le (by norm_num) hs
  have h := s.gain_bound hw hab P hsp n s.a [] (le_refl (w s.a))
  rw [(P.valid hw hsp s.a).start, ite_eq_left rfl, one_mul] at h
  refine le_trans ?_ h
  unfold scale
  have e := abs_max_sub_max_le_abs (s.gain w n (Potential.history w s.a []) s.a) P.speed (1 / 2)
  rw [max_eq_left hs, max_comm] at e
  exact e

/-- Both the scale and the true drift are at least 1/2, so taking
reciprocals amplifies absolute errors by at most four. -/
theorem ratio_bound (hw : ∀ j, 0 < w j) (hab : w s.a ≤ w s.b) (P : Potential w)
    (hs : 1 / 2 ≤ P.speed) (n : ℕ) :
    |1 / s.scale w n - 1 / P.speed| ≤ 4 * (s.err w n / w s.a) := by
  have hd : 1 / 2 ≤ s.scale w n := le_max_left _ _
  have hd' : 0 < s.scale w n := by linarith
  have hs' : 0 < P.speed := by linarith
  have hprod : 1 / 4 ≤ s.scale w n * P.speed := by
    nlinarith [mul_le_mul hd hs (by norm_num) hd'.le]
  rw [div_sub_div _ _ hd'.ne' hs'.ne', one_mul, mul_one, abs_div, abs_sub_comm,
    abs_of_pos (mul_pos hd' hs'), div_le_iff₀ (mul_pos hd' hs')]
  apply (s.scale_bound hw hab P hs n).trans
  have he := div_nonneg (s.err_nonneg hw n) (hw s.a).le
  linarith only [mul_le_mul_of_nonneg_left hprod he]

private theorem normalized_bound {x q D v ε : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hd : 1 / 2 ≤ D) (hx : |x - q * v| ≤ ε) (he : |D - v| ≤ ε) :
    |x / D - q| ≤ 4 * ε := by
  have hp : 0 < D := by linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans hx
  have hmul : |q * v - q * D| ≤ ε := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hq.1, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_left he hq.1).trans
      ((mul_le_mul_of_nonneg_right hq.2 hε).trans (by rw [one_mul]))
  have h := (abs_sub_le x (q * v) (q * D)).trans (add_le_add hx hmul)
  rw [div_sub' hp.ne', mul_comm D q, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  nlinarith

/-- For positive weights these estimates enclose the very policy used
in the reciprocal-drift upper bound, at every prefix and depth. -/
theorem certify_policy (hw : ∀ j, 0 < w j) (hab : w s.a ≤ w s.b)
    (P : Potential w) (hs : 1 / 2 ≤ P.speed) (i : Site) :
    s.Certifies w i (P.policy i) := by
  have hsp : 0 < P.speed := lt_of_lt_of_le (by norm_num) hs
  have v := P.valid hw hsp i
  intro n h j
  let q := fun k => s.gain w n (Potential.history w i h) k / s.scale w n
  have small (k : Site) (hk : w s.a ≤ w k) :
      |q k - P.policy i h k| ≤ 4 * (s.err w n / w s.a) := by
    have hk1 : P.policy i h k ≤ 1 := by
      rw [← v.total h]
      exact Finset.single_le_sum (fun l _ => v.nonneg h l) (Finset.mem_univ _)
    exact normalized_bound ⟨v.nonneg h k, hk1⟩ (le_max_left _ _)
      (s.gain_bound hw hab P hsp n i h hk) (s.scale_bound hw hab P hs n)
  have ha := small s.a le_rfl
  have hb := small s.b hab
  have eq : s.radius w n = 4 * (s.err w n / w s.a) + 4 * (s.err w n / w s.a) := by
    unfold radius
    ring
  rw [eq]
  change |(if j = s.c then 1 - q s.a - q s.b else q j) - P.policy i h j| ≤ _
  rcases s.cases j with rfl | rfl | rfl
  · rw [ite_eq_left rfl]
    have total := v.total h
    rw [s.sum_sites] at total
    exact abs_le.mpr ⟨by linarith [abs_le.mp ha, abs_le.mp hb],
      by linarith [abs_le.mp ha, abs_le.mp hb]⟩
  · rw [ite_eq_right s.ca.symm]
    exact ha.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hb))
  · rw [ite_eq_right s.cb.symm]
    exact hb.trans (le_add_of_nonneg_right ((abs_nonneg _).trans ha))

end TwoServer.Labels
