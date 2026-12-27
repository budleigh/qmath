module

public import Proofs.Marginals
public import Proofs.Metric

@[expose] public section

/-! The approximation certificate belongs to the very plan used for
the competitive guarantee, including when one leg vanishes. -/

noncomputable section
namespace TwoServer

open Filter Topology

theorem sorted_labels {w : Work} (sep : ∀ i j, i ≠ j → 0 < Online.d w i j) :
    ∃ s : Labels, w s.c ≤ w s.a ∧ 0 < w s.a ∧ w s.a ≤ w s.b := by
  obtain ⟨c, _, hc⟩ := Finset.univ.exists_min_image w Finset.univ_nonempty
  have others : ∀ j : Site, ∃ a b : Site, j ≠ a ∧ j ≠ b ∧ a ≠ b := by decide
  obtain ⟨a,b,ca,cb,ab⟩ := others c
  have pos (j : Site) (h : c ≠ j) : 0 < w j := by
    have d := sep c j h
    rw [Online.d, ite_eq_right h] at d
    linarith [hc j (Finset.mem_univ _)]
  rcases le_total (w a) (w b) with h|h
  · exact ⟨⟨c,a,b,ca,cb,ab⟩, hc a (Finset.mem_univ _), pos a ca, h⟩
  · exact ⟨⟨c,b,a,cb,ca,ab.symm⟩, hc b (Finset.mem_univ _), pos b cb, h⟩

/-- For any common speed floor v ≥ 1/2, get a single plan and a
geometrically shrinking error certificate for that plan. -/
theorem Labels.certified_plan (s : Labels) {v : ℝ} (hv : 1 / 2 ≤ v)
    (speed : ∀ u : Work, (∀ j, 0 < u j) → ∃ P : Potential u, v ≤ P.speed)
    (w : Work) (hw : ∀ j, 0 ≤ w j) (ha : 0 < w s.a) (hab : w s.a ≤ w s.b) (i : Site) :
    ∃ p : Online.Plan, Online.Valid p i ∧
      (∀ tr, Serves tr → Online.cost p w [] (tr.map Prod.fst) ≤
        (1 / v) * Online.offline w i tr + (2 * (∑ k, w k) / v + (∑ k, w k))) ∧
      s.Certifies w i p := by
  have hv' : 0 < v := lt_of_lt_of_le (by norm_num) hv
  let B := fun u : Work => 2 * (∑ k, u k) / v + (∑ k, u k)
  apply s.extend_certificate (1 / v) i B (by unfold B; fun_prop) _ w hw ha hab
  intro u hu hle
  obtain ⟨P, hl⟩ := speed u hu
  exact ⟨P.policy i, P.valid hu (hv'.trans_le hl) i, P.policy_bound hu hv' hl i,
    s.certify_policy hu hle P (hv.trans hl) i⟩

end TwoServer
