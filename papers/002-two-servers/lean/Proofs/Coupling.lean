module

public import Proofs.Epoch

@[expose] public section

/-! The optional update preserves the drift equation. Two epochs contain
a specific synchronizing word with positive probability. Bounding the
oscillation of the error avoids taking a limit of the additive drift. -/

noncomputable section
namespace TwoServer.Labels

variable (s : Labels) {w : Work}

theorem sum_sites (f : Site → ℝ) :
    ∑ j, f j = f s.c + (f s.a + f s.b) := by
  have hu : Finset.univ = ({s.c, s.a, s.b} : Finset Site) := by
    ext j
    simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using
      (s.cases j)
  rw [hu, Finset.sum_insert (by simp [s.ca, s.cb]),
    Finset.sum_insert (by simp [s.ab]), Finset.sum_singleton]

private theorem weights (ha : 0 < w s.a) (hb : 0 < w s.b) (hc : 0 ≤ w s.c) :
    0 < s.weightSum w ∧ s.beta w ∈ Set.Ioc (0 : ℝ) 1 ∧ s.prob w ∈ Set.Ioc (0 : ℝ) 1 := by
  have hy : 0 < s.weightSum w := add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb)
  refine ⟨hy, ⟨div_pos (one_div_pos.mpr hb) hy, (div_le_one hy).mpr ?_⟩, ?_⟩
  · exact le_add_of_nonneg_left (one_div_pos.mpr ha).le
  · have h := mul_nonneg hc hy.le
    exact ⟨one_div_pos.mpr (by linarith), one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_right h) |>.trans (by norm_num)⟩

theorem rate_bounds (ha : 0 < w s.a) (hb : 0 < w s.b) (hc : 0 ≤ w s.c) :
    0 ≤ s.rate w ∧ s.rate w < 1 := by
  obtain ⟨_, ⟨hb',hb1⟩, hp,hp1⟩ := s.weights ha hb hc
  have h := mul_pos hp hb'
  have h1 : s.prob w * s.beta w ≤ 1 := (mul_le_mul_of_nonneg_left hb1 hp.le).trans
    (by simpa using hp1)
  unfold rate
  constructor
  · rw [sq]
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h1 h.le).trans (by simpa using h1))
  · exact sub_lt_self _ (pow_pos h _)

private theorem pair_eq (hw : ∀ j, 0 < w j) (P : Potential w) {V : Work}
    (hV : Admissible w V) :
    s.pair w P.H V = P.H V +
      (P.speed - (P.H (update w s.c V) - P.H V) / w s.c) / s.weightSum w := by
  have ha := hw s.a
  have hb := hw s.b
  have hy := (s.weights ha hb (hw s.c).le).1
  have hc : 1 - s.beta w = (1 / w s.a) / s.weightSum w := by
    rw [sub_eq_iff_eq_add, beta, ← add_div, ← weightSum, div_self hy.ne']
  rw [← P.balance V hV, s.sum_sites, add_sub_cancel_left, pair, mix, hc, beta]
  field_simp
  unfold weightSum
  field_simp
  ring

/-- One compressed epoch has exactly the original drift divided by Y. -/
theorem tick_balance (hw : ∀ j, 0 < w j) (P : Potential w) {V : Work}
    (hV : Admissible w V) :
    s.tick w P.H V = P.H V + P.speed / s.weightSum w := by
  rw [tick, s.pair_eq hw P (hV.updated _), s.pair_eq hw P hV, update_twice]
  have hc := hw s.c
  have hy := (s.weights (hw s.a) (hw s.b) hc.le).1
  have hd : 0 < 1 + w s.c * s.weightSum w := by positivity
  unfold mix prob
  field_simp
  ring

/-- The epoch that updates c and then b. -/
def reset (w : Work) (V : Work) := update w s.b (update w s.c V)

private theorem hit_cap {V : Work} (h : V s.a ≤ V s.b) (hab : w s.a ≤ w s.b)
    (hc : 0 ≤ w s.c) (j : Site) :
    s.reset w V j = (if j = s.a then 0 else w s.a) + V s.a := by
  have ce : update w s.c V s.c = V s.a + w s.a := by
    refine le_antisymm (update_le s.ca.symm) (le_update_iff.mpr ?_)
    intro k hk
    rcases s.cases k with he|he|he
    · contradiction
    · rw [he]
    · rw [he]; exact add_le_add h hab
  have be : s.reset w V s.b = V s.a + w s.a := by
    unfold reset
    refine le_antisymm ((update_le s.ab).trans (by rw [update_other s.ca.symm]))
      (le_update_iff.mpr ?_)
    intro k hk
    rcases s.cases k with he|he|he
    · rw [he, ce]; exact le_add_of_nonneg_right hc
    · rw [he, update_other s.ca.symm]
    · contradiction
  rcases s.cases j with he|he|he
  · rw [he, reset, update_other s.cb, ce, ite_eq_right s.ca, add_comm]
  · rw [he, reset, update_other s.ab, update_other s.ca.symm, ite_eq_left rfl, zero_add]
  · rw [he, be, ite_eq_right s.ab.symm, add_comm]

/-- After c,b,c,b the dependence on the initial state is just a common shift. -/
theorem synchronize {V : Work} (hV : Admissible w V) (hab : w s.a ≤ w s.b) :
    s.reset w (s.reset w V) = fun j => (if j = s.a then 0 else w s.a) + V s.a := by
  have h : s.reset w V s.a ≤ s.reset w V s.b := by
    rw [reset, update_other s.ab, update_other s.ca.symm]
    apply le_update_iff.mpr
    intro k _
    exact (hV k s.a).trans (add_le_add_left (hV.le_update s.c k) _)
  funext j
  rw [s.hit_cap h hab (by linarith [hV s.c s.c]), reset, update_other s.ab,
    update_other s.ca.symm]

private def shift (F : Work → ℝ) : Prop :=
  ∀ (U : Work) (t : ℝ), F (fun j => U j + t) = F U + t

private theorem tick_shift {F : Work → ℝ} (hf : shift F) (w : Work) :
    shift (s.tick w F) := by
  intro U t
  unfold shift at hf
  simp only [tick, pair, update_shift, hf, mix]
  ring

private theorem approx_shift (w : Work) (n : ℕ) : shift (s.approx w n) := by
  induction n with
  | zero => intro U t; rfl
  | succ n ih => exact s.tick_shift (s.tick_shift ih w) w

/-- The error is measured on differences. The common drift drops out. -/
private def gap (P : Potential w) (F : Work → ℝ) (U V : Work) :=
  F U - F V - (P.H U - P.H V)

private theorem mix_bound {t x y u v : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hx : |x| ≤ u) (hy : |y| ≤ v) :
    |mix t x y| ≤ mix t u v := by
  unfold mix
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ht.1.le)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2))

private theorem tick_gap {P : Potential w} (hw : ∀ j, 0 < w j)
    {F : Work → ℝ} {B : ℝ}
    (h : ∀ U V, Admissible w U → Admissible w V → |gap P F U V| ≤ B)
    {U V : Work} (hu : Admissible w U) (hv : Admissible w V) :
    |gap P (s.tick w F) U V| ≤
      mix (s.prob w * s.beta w) |gap P F (s.reset w U) (s.reset w V)| B := by
  obtain ⟨_, hb, hp⟩ := s.weights (hw s.a) (hw s.b) (hw s.c).le
  have he : gap P (s.tick w F) U V =
      mix (s.prob w)
        (mix (s.beta w) (gap P F (s.reset w U) (s.reset w V))
          (gap P F (update w s.a (update w s.c U)) (update w s.a (update w s.c V))))
        (mix (s.beta w) (gap P F (update w s.b U) (update w s.b V))
          (gap P F (update w s.a U) (update w s.a V))) := by
    have ht : P.H U - P.H V = s.tick w P.H U - s.tick w P.H V := by
      rw [s.tick_balance hw P hu, s.tick_balance hw P hv]
      ring
    unfold gap
    rw [ht]
    unfold reset tick pair mix
    ring
  rw [he]
  refine (mix_bound hp (mix_bound hb le_rfl
    (h _ _ ((hu.updated _).updated _) ((hv.updated _).updated _))) (mix_bound hb
      (h _ _ (hu.updated _) (hv.updated _)) (h _ _ (hu.updated _) (hv.updated _)))).trans ?_
  unfold mix
  exact le_of_eq (by ring)

private theorem contract {P : Potential w} (hw : ∀ j, 0 < w j) (hab : w s.a ≤ w s.b)
    {F : Work → ℝ} (hf : shift F) {B : ℝ}
    (h : ∀ U V, Admissible w U → Admissible w V → |gap P F U V| ≤ B)
    (U V : Work) (hu : Admissible w U) (hv : Admissible w V) :
    |gap P (s.tick w (s.tick w F)) U V| ≤ B * s.rate w := by
  obtain ⟨_, hb, hp⟩ := s.weights (hw s.a) (hw s.b) (hw s.c).le
  have zero : gap P F (s.reset w (s.reset w U)) (s.reset w (s.reset w V)) = 0 := by
    rw [s.synchronize hu hab, s.synchronize hv hab, gap, hf, hf, P.shift, P.shift]
    ring
  have step (X Y : Work) (hx : Admissible w X) (hy : Admissible w Y) :
      |gap P (s.tick w F) X Y| ≤ B := by
    refine (s.tick_gap hw h hx hy).trans ?_
    have hl := h _ _ ((hx.updated s.c).updated s.b) ((hy.updated s.c).updated s.b)
    unfold mix reset
    linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hp.1 hb.1).le]
  have atReset := s.tick_gap hw h ((hu.updated s.c).updated s.b)
    ((hv.updated s.c).updated s.b)
  change |gap P (s.tick w F) (s.reset w U) (s.reset w V)| ≤
    mix _ |gap P F (s.reset w (s.reset w U)) (s.reset w (s.reset w V))| _ at atReset
  rw [zero, abs_zero] at atReset
  refine (s.tick_gap hw step hu hv).trans ?_
  unfold mix rate
  refine (add_le_add_left
    (mul_le_mul_of_nonneg_left atReset (mul_pos hp.1 hb.1).le) _).trans ?_
  unfold mix
  exact le_of_eq (by ring)

private theorem start_gap (hw : ∀ j, 0 < w j) (P : Potential w) {U : Work}
    (hu : Admissible w U) : |U 0 - P.H U| ≤ ∑ j, w j := by
  let W := ∑ j, w j
  have bound (j : Site) : w j ≤ W :=
    Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ _)
  have hi := P.mono (show U ≤ fun j => (0 : Work) j + (U 0 + W) from
    fun j => by simp only [Pi.zero_apply, zero_add]; linarith [hu 0 j, bound 0])
  have lo := P.mono (show (fun j => (0 : Work) j + (U 0 - W)) ≤ U from
    fun j => by simp only [Pi.zero_apply, zero_add]; linarith [hu j 0, bound j])
  rw [P.shift, P.zero, zero_add] at hi lo
  change |U 0 - P.H U| ≤ W
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- A geometric truncation bound independent of the request prefix. -/
theorem difference_bound (hw : ∀ j, 0 < w j) (hab : w s.a ≤ w s.b)
    (P : Potential w) (n : ℕ) (U V : Work) (hu : Admissible w U) (hv : Admissible w V) :
    |s.approx w n U - s.approx w n V - (P.H U - P.H V)| ≤ s.err w n := by
  induction n generalizing U V with
  | zero =>
    rw [approx, err, pow_zero, mul_one]
    have h1 := abs_le.mp (start_gap hw P hu)
    have h2 := abs_le.mp (start_gap hw P hv)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ n ih =>
    rw [approx, err, pow_succ, ← mul_assoc]
    exact s.contract (P := P) hw hab (s.approx_shift w n) (B := s.err w n) ih U V hu hv

end TwoServer.Labels
