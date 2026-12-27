module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Work vectors and the potential interface for the three-site problem. -/
noncomputable section
namespace TwoServer

abbrev Work := Fin 3 → ℝ

def Admissible (w V : Work) : Prop := ∀ i j, V j ≤ V i + w i

theorem others_nonempty (r : Fin 3) : (Finset.univ.erase r).Nonempty := by
  fin_cases r <;> decide

def update (w : Work) (r : Fin 3) (V : Work) : Work :=
  fun i => if i = r then
    (Finset.univ.erase r).inf' (others_nonempty r) (fun j => V j + w j)
  else V i

@[simp] theorem update_other {w V : Work} {r i : Fin 3} (h : i ≠ r) :
    update w r V i = V i := ite_eq_right h

theorem update_le {w V : Work} {r i : Fin 3} (h : i ≠ r) :
    update w r V r ≤ V i + w i := by
  simp only [update, ite_eq_left]
  exact Finset.inf'_le (fun j => V j + w j) (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

theorem le_update_iff {w V : Work} {r : Fin 3} {x : ℝ} :
    x ≤ update w r V r ↔ ∀ i, i ≠ r → x ≤ V i + w i := by
  constructor
  · exact fun h i hi => h.trans (update_le hi)
  · intro h
    simp only [update, ite_eq_left]
    exact Finset.le_inf' _ _ (fun i hi => h i (Finset.mem_erase.mp hi).1)

theorem Admissible.le_update {w V : Work} (h : Admissible w V) (r : Fin 3) :
    V ≤ update w r V := by
  intro i
  by_cases hi : i = r
  · subst i
    exact le_update_iff.mpr (fun j _ => h j r)
  · exact (update_other hi).ge

theorem Admissible.updated {w V : Work} (h : Admissible w V) (r : Fin 3) :
    Admissible w (update w r V) := by
  intro i j
  by_cases hj : j = r
  · subst j
    by_cases hi : i = r
    · subst i
      exact le_add_of_nonneg_right (by linarith [h r r])
    · rw [update_other hi]
      exact update_le hi
  · rw [update_other hj]
    exact (h i j).trans (add_le_add_left (h.le_update r i) _)

@[simp] theorem update_twice (w V : Work) (r : Fin 3) :
    update w r (update w r V) = update w r V := by
  ext i
  by_cases hi : i = r
  · subst i
    apply le_antisymm
    · exact le_update_iff.mpr fun j hj => (update_le hj).trans (by rw [update_other hj])
    · exact le_update_iff.mpr fun j hj => by rw [update_other hj]; exact update_le hj
  · exact update_other hi

theorem update_mono (w : Work) (r : Fin 3) : Monotone (update w r) := by
  intro u v h i
  by_cases hi : i = r
  · subst i
    exact le_update_iff.mpr fun j hj => (update_le hj).trans (add_le_add_left (h j) _)
  · rw [update_other hi, update_other hi]
    exact h i


structure Potential (w : Work) where
  H : Work → ℝ
  speed : ℝ
  mono : Monotone H
  shift : ∀ (V : Work) (c : ℝ), H (fun i => V i + c) = H V + c
  zero : H 0 = 0
  continuous : Continuous H
  balance : ∀ V, Admissible w V → ∑ r, (H (update w r V) - H V) / w r = speed
  cross : ∀ V, Admissible w V → ∀ r j, j ≠ r →
    H (update w j V) - H V ≤ H (update w j (update w r V)) - H (update w r V)

end TwoServer
