module

public import Proofs.Converse

@[expose] public section

/-! Sharpness for arbitrary causal movements of two labeled servers.
Only the marginal laws of consecutive positions are needed. A policy may
have private memory, move both servers, move on a hit or put them together.
The initial pair is also arbitrary. -/

noncomputable section
namespace TwoServer

abbrev Positions := Site × Site

/-- A history h is newest first. The flow is the joint distribution of
the positions immediately before and after request r, given the input
prefix h followed by r. Neither marginal can depend on future requests. -/
structure Motion (a b : Site) where
  mass : List Site → Positions → ℝ
  flow : List Site → Site → Positions → Positions → ℝ
  initial : ∀ x, mass [] x = if x = (a,b) then 1 else 0
  nonneg : ∀ h r x y, 0 ≤ flow h r x y
  source : ∀ h r x, ∑ y, flow h r x y = mass h x
  target : ∀ h r y, ∑ x, flow h r x y = mass (r :: h) y
  serves : ∀ h r x y, r ≠ y.1 → r ≠ y.2 → flow h r x y = 0

namespace Motion

variable {a b : Site} (A : Motion a b)

def step (δ : Site → Site → ℝ) (h : List Site) (r : Site) : ℝ :=
  ∑ x, ∑ y, A.flow h r x y * (δ x.1 y.1 + δ x.2 y.2)

/-- Expected travel through a history, newest request first. -/
def cost (δ : Site → Site → ℝ) : List Site → ℝ
  | [] => 0
  | r :: h => cost δ h + A.step δ h r

theorem mass_nonneg (h : List Site) (x : Positions) : 0 ≤ A.mass h x := by
  rw [← A.source h 0 x]
  exact Finset.sum_nonneg fun y _ => A.nonneg h 0 x y

theorem total (h : List Site) : ∑ x, A.mass h x = 1 := by
  induction h with
  | nil => simp [A.initial]
  | cons r h ih =>
    simp_rw [← A.target h r]
    rw [Finset.sum_comm]
    simp_rw [A.source h r]
    exact ih

def absent (x : Positions) (r : Site) : ℝ :=
  if r ≠ x.1 ∧ r ≠ x.2 then 1 else 0

def miss (h : List Site) (r : Site) : ℝ :=
  ∑ x, A.mass h x * absent x r

/-- Colocated servers leave two sites uncovered. -/
theorem miss_total (h : List Site) : 1 ≤ ∑ r, A.miss h r := by
  unfold miss
  rw [Finset.sum_comm, ← A.total h]
  apply Finset.sum_le_sum
  intro x _
  have vacant : ∀ i j : Site, ∃ r, r ≠ i ∧ r ≠ j := by decide
  obtain ⟨r, hr⟩ := vacant x.1 x.2
  have ht (j : Site) (_ : j ∈ Finset.univ) : 0 ≤ A.mass h x * absent x j := by
    apply mul_nonneg (A.mass_nonneg h x)
    unfold absent
    split <;> simp
  simpa [absent, hr] using Finset.single_le_sum ht (Finset.mem_univ r)

def weight (w : Work) (x : Positions) := w x.1 + w x.2

def credit (w : Work) (h : List Site) :=
  2 * (∑ j, w j) - ∑ x, A.mass h x * weight w x

private theorem credit_nonneg {w : Work} (hw : ∀ j, 0 < w j) (h : List Site) :
    0 ≤ A.credit w h := by
  have hw' (j : Site) : w j ≤ ∑ k, w k :=
    Finset.single_le_sum (fun k _ => (hw k).le) (Finset.mem_univ j)
  apply sub_nonneg.mpr
  calc
    _ ≤ ∑ x, A.mass h x * (2 * (∑ k, w k)) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (A.mass_nonneg h x)
      unfold weight
      linarith only [hw' x.1, hw' x.2]
    _ = _ := by rw [← Finset.sum_mul, A.total, one_mul]

private theorem movement {w : Work} (hw : ∀ j, 0 < w j)
    (x y : Positions) (r : Site) (served : r = y.1 ∨ r = y.2) :
    2 * absent x r * w r + weight w x - weight w y ≤
      Online.d w x.1 y.1 + Online.d w x.2 y.2 := by
  have leg (j k : Site) : w j - w k ≤ Online.d w j k := by
    by_cases he : j = k
    · simp [he, Online.d]
    · rw [Online.d, ite_eq_right he]
      linarith [hw k]
  unfold absent weight
  split
  next miss =>
    rcases served with h | h
    · subst r
      rw [Online.d, ite_eq_right miss.1.symm]
      linarith only [leg x.2 y.2]
    · subst r
      rw [show Online.d w x.2 y.2 = w x.2 + w y.2 from ite_eq_right miss.2.symm]
      linarith only [leg x.1 y.1]
  next => linarith only [leg x.1 y.1, leg x.2 y.2]

/-- On each miss at least one server arrives from a different site.
Its movement contributes twice the requested weight after accounting for
the change of occupied weight. All other movements have nonnegative surplus. -/
theorem increment {w : Work} (hw : ∀ j, 0 < w j)
    (h : List Site) (r : Site) :
    A.cost (Online.d w) h + 2 * A.miss h r * w r +
      (A.credit w (r :: h) - A.credit w h) ≤ A.cost (Online.d w) (r :: h) := by
  have hs (f : Positions → ℝ) :
      (∑ x, ∑ y, A.flow h r x y * f x) = ∑ x, A.mass h x * f x := by
    simp only [← Finset.sum_mul, A.source]
  have ht (f : Positions → ℝ) :
      (∑ x, ∑ y, A.flow h r x y * f y) = ∑ y, A.mass (r :: h) y * f y := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, A.target]
  have bound :
      (∑ x, ∑ y, A.flow h r x y * (2 * absent x r * w r + weight w x - weight w y)) ≤
      A.step (Online.d w) h r := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    by_cases ok : r = y.1 ∨ r = y.2
    · exact mul_le_mul_of_nonneg_left (movement hw x y r ok) (A.nonneg h r x y)
    · have miss := not_or.mp ok
      simp [A.serves h r x y miss.1 miss.2]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at bound
  rw [hs, hs, ht] at bound
  have charge : (∑ x, A.mass h x * (2 * absent x r * w r)) = 2 * A.miss h r * w r := by
    simp only [miss, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [charge] at bound
  rw [cost]
  unfold credit
  linarith only [bound]

end Motion

/-- Compare the full causal joint laws with every labeled serving schedule
on the same input and starting at the same pair, even if it coincides. -/
def CompetitiveGeneral (δ : Site → Site → ℝ) (R : ℝ) (a b : Site) : Prop :=
  ∃ (A : Motion a b) (B : ℝ), 0 ≤ B ∧ ∀ s : Schedule, Covers s →
    A.cost δ (s.map Prod.fst).reverse ≤ R * travel δ a b s + B

private theorem change_start {δ : Site → Site → ℝ} (hδ : Metric3 δ)
    (a b x y : Site) (s : Schedule) :
    travel δ a b s ≤ travel δ x y s + (δ a x + δ b y) := by
  cases s with
  | nil => simp [travel, add_nonneg (hδ.nonneg a x) (hδ.nonneg b y)]
  | cons entry s =>
    obtain ⟨r,u,v⟩ := entry
    simp only [travel]
    linarith only [hδ.triangle a x u, hδ.triangle b y v]

/-- For tracing back we may use the reference pair (1,2). Changing the
starting positions costs at most a fixed additive amount. -/
theorem CompetitiveGeneral.necessary {w : Work} (hw : ∀ j, 0 < w j)
    (hδ : Metric3 (Online.d w)) (P : Potential w)
    {R : ℝ} (hR : 0 ≤ R) {a b : Site} (hc : CompetitiveGeneral (Online.d w) R a b) :
    1 ≤ R * P.speed := by
  obtain ⟨A, B, _, hb⟩ := hc
  refine P.necessaryCost hw hR 0 (p := A.miss) A.miss_total
    (C := A.cost (Online.d w)) (U := A.credit w)
    (B := B + R * (Online.d w a 1 + Online.d w b 2))
    rfl (A.credit_nonneg hw) (A.increment hw) ?_
  intro tr ok
  obtain ⟨s, hs, hr, he⟩ := lift_trace w tr ok 0 1 2 (by unfold PairAt; decide)
  have h := hb s hs
  rw [hr] at h
  have le := change_start hδ a b 1 2 s
  rw [he] at le
  linarith only [h, mul_le_mul_of_nonneg_left le hR]

theorem noSmallerGeneral (R : ℝ) (hR : 1 ≤ R)
    (hlt : R < Real.exp 1 / (Real.exp 1 - 1)) :
    ∃ δ : Site → Site → ℝ, Metric3 δ ∧ (∀ x y, x ≠ y → 0 < δ x y) ∧
      ∀ a b, ¬ CompetitiveGeneral δ R a b := by
  obtain ⟨w, hw, P, slow⟩ := slowStar R hR hlt
  have hd : Metric3 (Online.d w) := by
    constructor
    · simp [Online.d]
    · intro i j
      by_cases h : i = j
      · subst j; rfl
      · simp [Online.d, h, Ne.symm h, add_comm]
    · intro i j k
      unfold Online.d
      have hi := hw i
      have hj := hw j
      have hk := hw k
      split_ifs <;> subst_vars <;> first | contradiction | linarith
  refine ⟨Online.d w, hd, ?_, ?_⟩
  · intro x y h
    rw [Online.d, ite_eq_right h]
    exact add_pos (hw x) (hw y)
  · intro a b h
    exact not_le.mpr slow (h.necessary hw hd P (by linarith : 0 ≤ R))

end TwoServer
