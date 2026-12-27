module

public import Proofs.Work
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Potential from random future requests

Average a terminal work coordinate over suffixes drawn with probabilities
proportional to inverse weights. Work updates preserve pointwise meets. Thus
each expected terminal coordinate is supermodular, which supplies the
cross-request inequalities. A common ultralimit of centered Cesàro means
removes the horizon, with no restriction on the denominators of the weights.
-/

noncomputable section
open Filter Topology
namespace TwoServer

theorem update_shift (w : Work) (r : Fin 3) (V : Work) (c : ℝ) :
    update w r (fun i => V i + c) = fun i => update w r V i + c := by
  ext i
  by_cases hi : i = r
  · subst i
    apply le_antisymm
    · rw [← sub_le_iff_le_add]
      apply le_update_iff.mpr
      intro j hj
      have h := update_le (w := w) (V := fun i => V i + c) hj
      linarith
    · apply le_update_iff.mpr
      intro j hj
      linarith [update_le (w := w) (V := V) hj]
  · rw [update_other hi, update_other hi]

theorem update_inf (w : Work) (r : Fin 3) (U V : Work) :
    update w r (U ⊓ V) = update w r U ⊓ update w r V := by
  apply le_antisymm (le_inf (update_mono w r inf_le_left) (update_mono w r inf_le_right))
  intro i
  rw [Pi.inf_apply]
  by_cases hi : i = r
  · subst i
    apply le_update_iff.mpr
    intro j hj
    rw [Pi.inf_apply]
    rcases le_total (U j) (V j) with h|h
    · rw [inf_eq_left.mpr h]
      exact inf_le_left.trans (update_le hj)
    · rw [inf_eq_right.mpr h]
      exact inf_le_right.trans (update_le hj)
  · rw [update_other hi, update_other hi, update_other hi, Pi.inf_apply]

namespace Horizon

structure Shape (F : Work → ℝ) : Prop where
  mono : Monotone F
  shift : ∀ (V : Work) (t : ℝ), F (fun i => V i + t) = F V + t
  supermod : ∀ U V, F U + F V ≤ F (U ⊓ V) + F (U ⊔ V)

variable {F : Work → ℝ}

theorem Shape.precomp (h : Shape F) (w : Work) (r : Fin 3) :
    Shape (fun V => F (update w r V)) where
  mono := h.mono.comp (update_mono w r)
  shift := by intro V t; rw [update_shift, h.shift]
  supermod := by
    intro U V
    rw [update_inf]
    exact (h.supermod _ _).trans (add_le_add_right (h.mono (sup_le
      (update_mono w r le_sup_left) (update_mono w r le_sup_right))) _)

theorem Shape.center (h : Shape F) : Shape (fun V => F V - F 0) where
  mono := fun _ _ hUV => by linarith [h.mono hUV]
  shift := by intro V c; rw [h.shift]; ring
  supermod := by intro U V; linarith [h.supermod U V]

theorem Shape.cross (h : Shape F) {w V : Work} (ha : Admissible w V)
    {r j : Fin 3} (hne : j ≠ r) :
    F (update w j V) - F V ≤ F (update w j (update w r V)) - F (update w r V) := by
  have h₁ : update w j V ⊓ update w r V ≤ V := by
    intro i
    rw [Pi.inf_apply]
    by_cases hi : i = r
    · rw [update_other (hi.trans_ne hne.symm)]
      exact inf_le_left
    · rw [update_other hi]
      exact inf_le_right
  have h₂ : update w j V ⊔ update w r V ≤ update w j (update w r V) :=
    sup_le (update_mono w j (ha.le_update r)) ((ha.updated r).le_update j)
  linarith [h.supermod (update w j V) (update w r V), h.mono h₁, h.mono h₂]

theorem Shape.upper (h : Shape F) (U V : Work) : F U ≤ F V + dist U V := by
  rw [← h.shift]
  apply h.mono
  intro i
  have b := norm_le_pi_norm (U - V) i
  rw [Pi.sub_apply, Real.norm_eq_abs] at b
  rw [dist_eq_norm]
  linarith [(le_abs_self _).trans b]

theorem Shape.continuous (h : Shape F) : Continuous F := by
  refine Metric.continuous_iff.mpr fun V ε hε => ⟨ε, hε, fun U hUV => ?_⟩
  rw [Real.dist_eq]
  have h' := h.upper V U
  rw [dist_comm] at h'
  exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by linarith [h.upper U V], by linarith⟩) hUV

theorem Shape.bound (h : Shape F) (V : Work) : |F V - F 0| ≤ ‖V‖ := by
  have hl := h.upper V 0
  have hr := h.upper 0 V
  rw [dist_zero_right] at hl
  rw [dist_zero_left] at hr
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

def average {α : Type} (s : Finset α) (q : α → ℝ) (f : α → Work → ℝ) (V : Work) :=
  (∑ i ∈ s, q i * f i V) / ∑ i ∈ s, q i

theorem shape_average {α : Type} {s : Finset α} {q : α → ℝ} {f : α → Work → ℝ}
    (hs : s.Nonempty) (hq : ∀ i, 0 < q i) (hf : ∀ i, Shape (f i)) :
    Shape (average s q f) := by
  have den := Finset.sum_pos (s := s) (f := q) (fun i _ => hq i) hs
  constructor
  · intro U V h
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((hf i).mono h) (hq i).le) den.le
  · intro V t
    unfold average
    simp_rw [(hf _).shift, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_div, mul_div_cancel_left₀ _ den.ne']
  · intro U V
    unfold average
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ den.le
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((hf i).supermod U V) (hq i).le

def horizon (w : Work) : ℕ → Work → ℝ
  | 0 => fun V => V 0
  | n + 1 => average Finset.univ (fun r => 1 / w r)
      (fun r V => horizon w n (update w r V))

theorem horizon_shape {w : Work} (hw : ∀ i, 0 < w i) (n : ℕ) : Shape (horizon w n) := by
  induction n with
  | zero =>
    simp only [horizon]
    constructor
    · exact fun _ _ h => h 0
    · intros; rfl
    · intro U V
      rw [Pi.inf_apply, Pi.sup_apply, inf_add_sup]
  | succ n ih =>
    rw [horizon]
    exact shape_average Finset.univ_nonempty (fun r => one_div_pos.mpr (hw r))
      (fun r => ih.precomp w r)

def mean (w : Work) (n : ℕ) : Work → ℝ :=
  average (Finset.range (n + 1)) (fun _ => 1) (fun m V => horizon w m V - horizon w m 0)

theorem mean_shape {w : Work} (hw : ∀ i, 0 < w i) (n : ℕ) : Shape (mean w n) :=
  shape_average ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
    (fun _ => one_pos) (fun m => (horizon_shape hw m).center)

theorem mean_apply (w : Work) (n : ℕ) (V : Work) :
    mean w n V = (∑ m ∈ Finset.range (n+1), (horizon w m V - horizon w m 0)) / (↑n+1) := by
  simp [mean, average]

@[simp] theorem mean_zero (w : Work) (n : ℕ) : mean w n 0 = 0 := by simp [mean_apply]

def rate (w : Work) := ∑ i, 1 / w i

def drift (w : Work) (F : Work → ℝ) (V : Work) :=
  ∑ i, (F (update w i V) - F V) / w i

theorem drift_horizon {w : Work} (hw : ∀ i, 0 < w i) (n : ℕ) (V : Work) :
    drift w (horizon w n) V =
      (horizon w (n+1) V - horizon w n V) * rate w := by
  have hd : 0 < rate w :=
    Finset.sum_pos (fun i _ => one_div_pos.mpr (hw i)) Finset.univ_nonempty
  unfold rate at hd ⊢
  rw [sub_mul, horizon, average, div_mul_cancel₀ _ hd.ne']
  unfold drift
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

-- Centering affects neither the increments nor their telescoping sum.
theorem drift_mean {w : Work} (hw : ∀ i, 0 < w i) (n : ℕ) (V : Work) :
    drift w (mean w n) V =
      (horizon w (n+1) V - horizon w 0 V) * rate w / (↑n+1) := by
  calc
    drift w (mean w n) V =
        (∑ m ∈ Finset.range (n+1), drift w (horizon w m) V) / (↑n+1) := by
      unfold drift
      rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mean_apply, mean_apply, ← sub_div, ← Finset.sum_sub_distrib]
      simp only [sub_sub_sub_cancel_right, div_eq_mul_inv, ← Finset.sum_mul]
      ring
    _ = _ := by
      simp_rw [drift_horizon hw]
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun m => horizon w m V)]

theorem drift_diff_tendsto {w : Work} (hw : ∀ i, 0 < w i) (V : Work) :
    Tendsto (fun n => drift w (mean w n) V - drift w (mean w n) 0) atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun n : ℕ => 2 * ‖V‖ * |rate w| / (↑n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun _ => abs_nonneg _) (fun n => ?_)
  simp only [Function.comp_apply, drift_mean hw, ← sub_div, ← sub_mul, abs_div,
    abs_mul, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h₁ := (horizon_shape hw (n+1)).bound V
  have h₂ := (horizon_shape hw 0).bound V
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

-- The same ultrafilter is used at every V. Boundedness holds pointwise
-- even though the space of unnormalized work vectors is not compact.
theorem exists_limit {w : Work} (hw : ∀ i, 0 < w i) (u : Ultrafilter ℕ) :
    ∃ H : Work → ℝ, ∀ V, Tendsto (fun n => mean w n V) u (𝓝 (H V)) := by
  have h : ∀ V, ∃ x, Tendsto (fun n => mean w n V) u (𝓝 x) := by
    intro V
    have hl : Set.Icc (-‖V‖) ‖V‖ ∈ u.map (fun n => mean w n V) := by
      rw [Ultrafilter.mem_map]
      apply Filter.mem_of_superset (Filter.univ_mem (f := (u : Filter ℕ)))
      intro n _
      have hV := (mean_shape hw n).bound V
      rw [mean_zero, sub_zero, abs_le] at hV
      exact hV
    obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hl
    rw [Ultrafilter.coe_map] at hx
    exact ⟨x, hx⟩
  choose H hH using h
  exact ⟨H, hH⟩

theorem shape_limit {w : Work} (hw : ∀ i, 0 < w i)
    {u : Ultrafilter ℕ} {H : Work → ℝ}
    (hH : ∀ V, Tendsto (fun n => mean w n V) u (𝓝 (H V))) :
    Shape H where
  mono := fun U V hUV => le_of_tendsto_of_tendsto' (hH U) (hH V)
    (fun n => (mean_shape hw n).mono hUV)
  shift := by
    intro V t
    apply tendsto_nhds_unique (hH _)
    simp_rw [(mean_shape hw _).shift]
    exact (hH V).add tendsto_const_nhds
  supermod := fun U V => le_of_tendsto_of_tendsto' ((hH U).add (hH V))
    ((hH _).add (hH _)) (fun n => (mean_shape hw n).supermod U V)

theorem drift_limit {w : Work} (hw : ∀ i, 0 < w i)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    {H : Work → ℝ} (hH : ∀ V, Tendsto (fun n => mean w n V) u (𝓝 (H V))) (V : Work) :
    drift w H V = drift w H 0 := by
  have hl : ∀ U, Tendsto (fun n => drift w (mean w n) U) u (𝓝 (drift w H U)) := by
    intro U
    exact tendsto_finsetSum _ fun i _ => ((hH (update w i U)).sub (hH U)).div_const _
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hl V).sub (hl 0))
    ((drift_diff_tendsto hw V).mono_left hu))

end Horizon

open Horizon

/-- Existence for every strictly positive real triple of star weights. -/
theorem existsPotential (w : Work) (hw : ∀ i, 0 < w i) : Nonempty (Potential w) := by
  obtain ⟨H, hH⟩ := exists_limit hw (Ultrafilter.of atTop)
  have sh := shape_limit hw hH
  refine ⟨⟨H, drift w H 0, sh.mono, sh.shift, ?_, sh.continuous, ?_, ?_⟩⟩
  · apply tendsto_nhds_unique (hH 0)
    simp only [mean_zero]
    exact tendsto_const_nhds
  · exact fun V _ => drift_limit hw (Ultrafilter.of_le atTop) hH V
  · exact fun _ h _ _ hne => sh.cross h hne

end TwoServer
