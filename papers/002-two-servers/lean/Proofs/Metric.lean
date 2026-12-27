module

public import Proofs.Online
public import Proofs.Work
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# From hole traces to the ordinary two-server problem

A causal kernel chooses the next unoccupied site. A comparator specifies
two labeled positions at every step. Its servers may coincide or both
move, even on a hit. The proof constructs a serving hole trace no costlier
than any such comparator, without assuming an optimal lazy schedule.
-/

noncomputable section
namespace TwoServer

/-- Separation is unnecessary, so the conclusion covers pseudometrics too. -/
structure Metric3 (δ : Site → Site → ℝ) : Prop where
  self : ∀ i, δ i i = 0
  symm : ∀ i j, δ i j = δ j i
  triangle : ∀ i j k, δ i k ≤ δ i j + δ j k

variable {δ : Site → Site → ℝ}

theorem Metric3.nonneg (h : Metric3 δ) (i j : Site) : 0 ≤ δ i j := by
  linarith [h.self i, h.symm i j, h.triangle i j i]

theorem Metric3.star (h : Metric3 δ) :
    ∃ w : Work, (∀ i, 0 ≤ w i) ∧ δ = Online.d w := by
  let w : Work := fun i =>
    if i = 0 then (δ 0 1 + δ 0 2 - δ 1 2) / 2
    else if i = 1 then (δ 0 1 + δ 1 2 - δ 0 2) / 2
    else (δ 0 2 + δ 1 2 - δ 0 1) / 2
  refine ⟨w, ?_, ?_⟩
  · intro i
    unfold w
    split_ifs <;> linarith [h.symm 1 0, h.symm 2 1, h.triangle 1 0 2,
      h.triangle 0 1 2, h.triangle 0 2 1]
  · funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Online.d, w, h.self] <;>
      linarith [h.symm 0 1, h.symm 0 2, h.symm 1 2]

-- A schedule contains (request, first position after service, second
-- position after service), in chronological order.
abbrev Schedule := List (Site × Site × Site)

def Covers : Schedule → Prop
  | [] => True
  | (r, a, b) :: tr => (r = a ∨ r = b) ∧ Covers tr

def travel (δ : Site → Site → ℝ) (a b : Site) : Schedule → ℝ
  | [] => 0
  | (_, u, v) :: tr => δ a u + δ b v + travel δ u v tr

/-- The two online servers occupy the complement of the hole. -/
def PairAt (i x y : Site) : Prop := i ≠ x ∧ i ≠ y ∧ x ≠ y

/-- Match the servers at x,y to comparator servers at a,b. When the current
request misses, move the server matched to a comparator serving that request.
The triangle inequality pays its move and the new matching cost. -/
theorem dominate {w : Work} (h : Metric3 δ) (hd : δ = Online.d w)
    (s : Schedule) (ok : Covers s) (i x y a b : Site) (pair : PairAt i x y) :
    ∃ tr : Trace, Serves tr ∧ tr.map Prod.fst = s.map Prod.fst ∧
      Online.offline w i tr ≤ δ x a + δ y b + travel δ a b s := by
  induction s generalizing i x y a b with
  | nil =>
    exact ⟨[], trivial, rfl, by simpa [Online.offline, travel] using add_nonneg (h.nonneg x a) (h.nonneg y b)⟩
  | cons entry rest ih =>
    obtain ⟨r,u,v⟩ := entry
    obtain ⟨covered, tail⟩ := ok
    by_cases hit : i ≠ r
    · obtain ⟨tr, ht, he, hl⟩ := ih tail i x y u v pair
      refine ⟨(r,i) :: tr, ⟨hit,ht⟩, by simp [he], ?_⟩
      rw [Online.offline, ← hd, h.self, travel]
      linarith [h.triangle x a u, h.triangle y b v]
    · have miss : i = r := not_ne_iff.mp hit
      subst r
      obtain ⟨ix,iy,xy⟩ := pair
      rcases covered with hu | hv
      · subst u
        obtain ⟨tr, ht, he, hl⟩ := ih tail x i y i v ⟨ix.symm, xy, iy⟩
        refine ⟨(i,x) :: tr, ⟨ix.symm,ht⟩, by simp [he], ?_⟩
        rw [Online.offline, ← hd, travel, h.symm i x]
        rw [h.self] at hl
        linarith [h.triangle x a i, h.triangle y b v]
      · subst v
        obtain ⟨tr, ht, he, hl⟩ := ih tail y x i u i ⟨xy.symm, iy.symm, ix.symm⟩
        refine ⟨(i,y) :: tr, ⟨iy.symm,ht⟩, by simp [he], ?_⟩
        rw [Online.offline, ← hd, travel, h.symm i y]
        rw [h.self] at hl
        linarith [h.triangle x a u, h.triangle y b i]

/-- A row indexed by the past (newest first), current request and current
hole is the conditional law of the next hole. -/
abbrev Strategy := List Site → Site → Site → Site → ℝ

structure Legal (K : Strategy) : Prop where
  nonneg : ∀ h r i j, 0 ≤ K h r i j
  total : ∀ h r i, ∑ j, K h r i j = 1
  serves : ∀ h r i, K h r i r = 0
  hit : ∀ h r i j, i ≠ r → K h r i j = if j = i then 1 else 0

/-- Finite expectation for a request sequence fixed independently of K's draws. -/
def expectedTravel (K : Strategy) (δ : Site → Site → ℝ)
    (h : List Site) (i : Site) : List Site → ℝ
  | [] => 0
  | r :: rs => ∑ j, K h r i j * (δ i j + expectedTravel K δ (r :: h) j rs)

theorem expectedTravel_kernel (p : Online.Plan) (w : Work) (h : List Site)
    (i : Site) (rs : List Site) :
    expectedTravel (Online.kernel p) (Online.d w) h i rs = Online.expected p w h i rs := by
  induction rs generalizing h i with
  | nil => rfl
  | cons r rs ih => simp only [expectedTravel, Online.expected, ih]

def Competitive (δ : Site → Site → ℝ) (R : ℝ) (i : Site) : Prop :=
  ∃ (K : Strategy) (B : ℝ), Legal K ∧ 0 ≤ B ∧
    ∀ x y, PairAt i x y → ∀ s : Schedule, Covers s →
      expectedTravel K δ [] i (s.map Prod.fst) ≤ R * travel δ x y s + B

theorem Online.Valid.legal {i : Site} {p : Online.Plan} (hp : Online.Valid p i) :
    Legal (Online.kernel p) :=
  ⟨hp.kernel_nonneg, hp.kernel_total, hp.kernel_serve, Online.kernel_hit p⟩

/-- Transfer a bound for a specified plan, keeping its kernel unchanged. -/
theorem Online.Valid.travel_bound {i : Site} {p : Online.Plan} (hp : Online.Valid p i)
    {w : Work} (hδ : Metric3 δ) (hd : δ = Online.d w) {R B : ℝ} (hR : 0 ≤ R)
    (bound : ∀ tr, Serves tr → Online.cost p w [] (tr.map Prod.fst) ≤
      R * Online.offline w i tr + B) :
    ∀ x y, PairAt i x y → ∀ s : Schedule, Covers s →
      expectedTravel (Online.kernel p) δ [] i (s.map Prod.fst) ≤ R * travel δ x y s + B := by
  intro x y pair s ok
  obtain ⟨tr, served, eq, hle⟩ := dominate hδ hd s ok i x y x y pair
  rw [hδ.self, hδ.self, zero_add, zero_add] at hle
  rw [← eq, hd, expectedTravel_kernel, hp.expected_eq_cost]
  rw [hd] at hle
  exact (bound tr served).trans (add_le_add_left (mul_le_mul_of_nonneg_left hle hR) _)

/-- One causal randomized policy and one additive constant per initial
configuration, simultaneously against every labeled offline schedule. -/
theorem metric_of_star
    (stars : ∀ w : Work, (∀ i, 0 ≤ w i) → ∀ i,
      ∃ B, Online.Feasible w (Real.exp 1 / (Real.exp 1 - 1)) i B)
    (δ : Site → Site → ℝ) (hδ : Metric3 δ) (i : Site) :
    Competitive δ (Real.exp 1 / (Real.exp 1 - 1)) i := by
  obtain ⟨w, hw, hd⟩ := hδ.star
  obtain ⟨B, p, hp, cost⟩ := stars w hw i
  have hR : 0 ≤ Real.exp 1 / (Real.exp 1 - 1) :=
    div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp zero_le_one))
  refine ⟨Online.kernel p, max 0 B, hp.legal, le_max_left _ _, ?_⟩
  intro x y pair s ok
  exact (hp.travel_bound hδ hd hR cost x y pair s ok).trans
    (add_le_add_right (le_max_right _ _) _)

end TwoServer
