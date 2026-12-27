module

public import Proofs.Epoch

@[expose] public section

/-! Closure of the finite error certificates when the remaining leg c
may vanish. The estimated mass at c is a residual, so all denominators stay
positive at the limit. -/

noncomputable section
namespace TwoServer.Labels

open Filter Topology

variable {W V : ℕ → Work} {w v : Work}

private theorem update_limit (hw : Tendsto W atTop (𝓝 w)) (r : Site)
    (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun m => update (W m) r (V m)) atTop (𝓝 (update w r v)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  by_cases hk : k = r
  · subst k
    simp only [update, ite_eq_left]
    have aux (S : Finset Site) (hs : S.Nonempty) :
        Tendsto (fun m => S.inf' hs (fun j => V m j + W m j)) atTop
          (𝓝 (S.inf' hs (fun j => v j + w j))) := by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton j =>
        simp only [Finset.inf'_singleton]
        exact (hv.apply_nhds j).add (hw.apply_nhds j)
      | cons j S _ hs ih =>
        simp only [Finset.cons_eq_insert, Finset.inf'_insert hs]
        exact ((hv.apply_nhds j).add (hw.apply_nhds j)).min ih
    exact aux _ _
  · simp only [update_other hk]
    exact hv.apply_nhds k

private theorem history_limit (hw : Tendsto W atTop (𝓝 w)) (i : Site) (h : List Site) :
    Tendsto (fun m => Potential.history (W m) i h) atTop (𝓝 (Potential.history w i h)) := by
  induction h with
  | nil =>
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases hj : j = i
    · simp only [Potential.history, ite_eq_left hj]
      exact tendsto_const_nhds
    · simp only [Potential.history, ite_eq_right hj]
      exact hw.apply_nhds i
  | cons r h ih => exact update_limit hw r ih

private theorem mix_limit {P X Y : ℕ → ℝ} {p x y : ℝ}
    (hp : Tendsto P atTop (𝓝 p)) (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun m => mix (P m) (X m) (Y m)) atTop (𝓝 (mix p x y)) :=
  (hp.mul hx).add ((hp.const_sub 1).mul hy)

variable (s : Labels)

private theorem approx_limit (hw : Tendsto W atTop (𝓝 w))
    (hβ : Tendsto (fun m => s.beta (W m)) atTop (𝓝 (s.beta w)))
    (hq : Tendsto (fun m => s.prob (W m)) atTop (𝓝 (s.prob w)))
    (n : ℕ) (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun m => s.approx (W m) n (V m)) atTop (𝓝 (s.approx w n v)) := by
  have tick {F : Work → Work → ℝ}
      (hF : ∀ {X : ℕ → Work} {x : Work}, Tendsto X atTop (𝓝 x) →
        Tendsto (fun m => F (W m) (X m)) atTop (𝓝 (F w x)))
      {X : ℕ → Work} {x : Work} (hx : Tendsto X atTop (𝓝 x)) :
      Tendsto (fun m => s.tick (W m) (F (W m)) (X m)) atTop (𝓝 (s.tick w (F w) x)) := by
    have pair {Y : ℕ → Work} {y : Work} (hy : Tendsto Y atTop (𝓝 y)) :
        Tendsto (fun m => s.pair (W m) (F (W m)) (Y m)) atTop (𝓝 (s.pair w (F w) y)) :=
      mix_limit hβ (hF (update_limit hw s.b hy)) (hF (update_limit hw s.a hy))
    exact mix_limit hq (pair (update_limit hw s.c hx)) (pair hx)
  induction n generalizing V v with
  | zero => exact hv.apply_nhds 0
  | succ n ih =>
    exact tick (F := fun u => s.tick u (s.approx u n))
      (tick (F := fun u => s.approx u n) ih) hv

private theorem certificate_limit {P : ℕ → Online.Plan} {p : Online.Plan}
    (hw : Tendsto W atTop (𝓝 w)) (ha : 0 < w s.a) (hb : 0 < w s.b) (hc : 0 ≤ w s.c)
    (hp : Tendsto P atTop (𝓝 p)) (i : Site) (cert : ∀ m, s.Certifies (W m) i (P m)) :
    s.Certifies w i p := by
  have hu : 0 < s.weightSum w := add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb)
  have hu' : Tendsto (fun m => s.weightSum (W m)) atTop (𝓝 (s.weightSum w)) :=
    (tendsto_const_nhds.div (hw.apply_nhds s.a) ha.ne').add
      (tendsto_const_nhds.div (hw.apply_nhds s.b) hb.ne')
  have hβ : Tendsto (fun m => s.beta (W m)) atTop (𝓝 (s.beta w)) :=
    (tendsto_const_nhds.div (hw.apply_nhds s.b) hb.ne').div hu' hu.ne'
  have hq : Tendsto (fun m => s.prob (W m)) atTop (𝓝 (s.prob w)) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add ((hw.apply_nhds s.c).mul hu'))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc hu.le)).ne'
  intro n h j
  have gain {X : ℕ → Work} {x : Work} (hx : Tendsto X atTop (𝓝 x)) (r : Site) (hr : 0 < w r) :
      Tendsto (fun m => s.gain (W m) n (X m) r) atTop (𝓝 (s.gain w n x r)) :=
    ((s.approx_limit hw hβ hq n (update_limit hw r hx)).sub
      (s.approx_limit hw hβ hq n hx)).div (hw.apply_nhds r) hr.ne'
  have hscale : Tendsto (fun m => s.scale (W m) n) atTop (𝓝 (s.scale w n)) :=
    tendsto_const_nhds.max (gain (history_limit hw s.a []) s.a ha)
  have hpos : 0 < s.scale w n := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) (le_max_left _ _)
  have q (r : Site) (hr : 0 < w r) :=
    (gain (history_limit hw i h) r hr).div hscale hpos.ne'
  have est : Tendsto (fun m => s.estimate (W m) n i h j) atTop
      (𝓝 (s.estimate w n i h j)) := by
    rcases s.cases j with rfl | rfl | rfl
    · simp only [estimate, ite_eq_left]
      exact ((q s.a ha).const_sub 1).sub (q s.b hb)
    · simp only [estimate, ite_eq_right s.ca.symm]
      exact q s.a ha
    · simp only [estimate, ite_eq_right s.cb.symm]
      exact q s.b hb
  have hsum : Tendsto (fun m => ∑ r, W m r) atTop (𝓝 (∑ r, w r)) :=
    tendsto_finsetSum _ fun r _ => hw.apply_nhds r
  have hr := ((hq.mul hβ).pow 2).const_sub 1
  have rad : Tendsto (fun m => s.radius (W m) n) atTop (𝓝 (s.radius w n)) :=
    (((hsum.const_mul 2).mul (hr.pow n)).const_mul 8).div (hw.apply_nhds s.a) ha.ne'
  exact le_of_tendsto_of_tendsto (est.sub ((hp.apply_nhds h).apply_nhds j)).abs rad
    (.of_forall fun m => cert m n h j)

/-- Perturb every leg by the same amount to preserve their ordering. A
single convergent subsequence works for every prefix and every depth. -/
theorem extend_certificate (R : ℝ) (i : Site) (B : Work → ℝ) (hB : Continuous B)
    (hp : ∀ v : Work, (∀ j, 0 < v j) → v s.a ≤ v s.b →
      ∃ p : Online.Plan, Online.Valid p i ∧
        (∀ tr, Serves tr → Online.cost p v [] (tr.map Prod.fst) ≤ R * Online.offline v i tr + B v) ∧
        s.Certifies v i p)
    (w : Work) (hw : ∀ j, 0 ≤ w j) (ha : 0 < w s.a) (hab : w s.a ≤ w s.b) :
    ∃ p : Online.Plan, Online.Valid p i ∧
      (∀ tr, Serves tr → Online.cost p w [] (tr.map Prod.fst) ≤ R * Online.offline w i tr + B w) ∧
      s.Certifies w i p := by
  let W : ℕ → Work := fun n j => w j + 1 / ((n : ℝ) + 1)
  have hW (n : ℕ) (j : Site) : 0 < W n j := add_pos_of_nonneg_of_pos (hw j) (by positivity)
  have lim : Tendsto W atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [add_zero] using (tendsto_const_nhds (x := w j)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose P hv bound cert using fun n => hp (W n) (hW n) (add_le_add_left hab _)
  obtain ⟨p, φ, hφ, hplim⟩ := Online.plan_subseq P hv
  have hlim : Tendsto (W ∘ φ) atTop (𝓝 w) := lim.comp hφ.tendsto_atTop
  refine ⟨p, Online.valid_limit hplim (fun n => hv (φ n)), ?_,
    s.certificate_limit hlim ha (ha.trans_le hab) (hw s.c) hplim i (fun n => cert (φ n))⟩
  intro tr ok
  exact le_of_tendsto_of_tendsto (Online.cost_limit hplim hlim [] (tr.map Prod.fst))
    (((tendsto_const_nhds (x := R)).mul (Online.offline_limit hlim i tr)).add
      ((hB.tendsto w).comp hlim))
    (.of_forall fun n => bound (φ n) tr ok)

end TwoServer.Labels
