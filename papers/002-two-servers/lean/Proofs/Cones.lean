module

public import Proofs.Rays

@[expose] public section

/-! Three cones suffice on each level. On level zero the width constraints
x,y ≤ gap + remainder affect the decomposition. On all levels the polynomial
depends affinely on the exponential parameter, so testing both endpoints
of a rational enclosure suffices. -/

noncomputable section
namespace TwoServer.Poly

private theorem cover (l : ℕ) (x y a v : ℝ)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (ha' : a ≤ x) (hv : 0 ≤ v) (hv' : v ≤ x+y)
    (hzero : l = 0 → x ≤ a+v ∧ y ≤ a+v) :
    ∃ (j : ℕ) (r s t u : ℝ), j ≤ 2 ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧
      Ray l j r s t u = (x, y, a, v, max 0 (v-y)) := by
  by_cases hl : l = 0
  · obtain ⟨hx0, hy0⟩ := hzero hl
    subst l
    by_cases lo : v ≤ y
    · refine ⟨0, y-v, a-(y-v), x-a, v-(x-a), by decide, by linarith, by linarith,
        by linarith, by linarith, ?_⟩
      simp [Ray, max_eq_left (sub_nonpos.mpr lo)]
    · rw [max_eq_right (show 0 ≤ v-y by linarith)]
      -- Here z = v-y and 0 ≤ z ≤ x. Split on a+z = x.
      by_cases small : a + (v-y) ≤ x
      · refine ⟨1, v-y, a, x-a-(v-y), y-(x-a-(v-y)), by decide,
          by linarith, ha, by linarith, by linarith, ?_⟩
        simp [Ray]
        constructor <;> ring
      · refine ⟨2, a+(v-y)-x, x-(v-y), x-a, y, by decide,
          by linarith, by linarith, by linarith, hy, ?_⟩
        simp [Ray]
  · by_cases lo : v ≤ y
    · refine ⟨0, a, x-a, v, y-v, by decide, ha, by linarith, hv, by linarith, ?_⟩
      simp [Ray, hl, max_eq_left (sub_nonpos.mpr lo)]
    · rw [max_eq_right (show 0 ≤ v-y by linarith)]
      by_cases small : v-y ≤ a
      · refine ⟨1, v-y, a-(v-y), x-a, y, by decide, by linarith, by linarith,
          by linarith, hy, ?_⟩
        simp [Ray, hl]
      · refine ⟨2, a, v-y-a, x-(v-y), y, by decide, ha, by linarith,
          by linarith, hy, ?_⟩
        simp [Ray, hl]

def AffineIn (f : ℝ → ℝ) : Prop := ∃ a b, ∀ z, f z = a*z + b

theorem AffineIn.id : AffineIn (fun z => z) :=
  ⟨1, 0, fun z => by ring⟩

theorem AffineIn.const (c : ℝ) : AffineIn (fun _ => c) :=
  ⟨0, c, fun z => by ring⟩

theorem AffineIn.add {f g : ℝ → ℝ} (hf : AffineIn f) (hg : AffineIn g) :
    AffineIn (fun z => f z + g z) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  exact ⟨a+c,b+d,fun z => by simp only [hf, hg]; ring⟩

theorem AffineIn.sub {f g : ℝ → ℝ} (hf : AffineIn f) (hg : AffineIn g) :
    AffineIn (fun z => f z - g z) := by
  obtain ⟨a,b,hf⟩ := hf
  obtain ⟨c,d,hg⟩ := hg
  exact ⟨a-c,b-d,fun z => by simp only [hf, hg]; ring⟩

theorem AffineIn.mul_left {f : ℝ → ℝ} (c : ℝ) (hf : AffineIn f) :
    AffineIn (fun z => c * f z) := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨c*a,c*b,fun z => by simp only [hf]; ring⟩

theorem AffineIn.mul_right {f : ℝ → ℝ} (c : ℝ) (hf : AffineIn f) :
    AffineIn (fun z => f z * c) := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨a*c,b*c,fun z => by simp only [hf]; ring⟩

theorem test_affine (l side : ℕ) (m x y u v Z : ℝ) :
    AffineIn (fun E => test l side E m x y u v Z) := by
  rcases l with _ | _ | _ | l
  all_goals
    simp only [test]
    repeat' first
      | exact AffineIn.const _
      | exact AffineIn.id
      | apply AffineIn.sub
      | apply AffineIn.add
      | apply AffineIn.mul_left
      | apply AffineIn.mul_right

theorem AffineIn.interpolate {f : ℝ → ℝ} (hf : AffineIn f) {a b z : ℝ}
    (ha : a ≤ z) (hb : z ≤ b) (hfa : 0 ≤ f a) (hfb : 0 ≤ f b) : 0 ≤ f z := by
  obtain ⟨m,n,h⟩ := hf
  rw [h] at hfa hfb ⊢
  rcases le_total 0 m with hm | hm
  · exact hfa.trans (add_le_add_left (mul_le_mul_of_nonneg_left ha hm) _)
  · exact hfb.trans (add_le_add_left (mul_le_mul_of_nonpos_left hb hm) _)

theorem ofCones (h : OnCones) : Certified := by
  intro l side hl hs E m x y a v he₁ he₂ hm _ hy ha ha' hv hv' hx0 hy0
  have hzero : l = 0 → x ≤ a+v ∧ y ≤ a+v := by
    rintro rfl
    norm_num at hm
    subst m
    simpa using And.intro hx0 hy0
  obtain ⟨j,r,s,t,u,hj,hr,hs',ht,hu,eq⟩ := cover l x y a v hy ha ha' hv hv' hzero
  have ex : ∃ d : ℝ, 0 ≤ d ∧ (if l = 3 then 3 + d else (l : ℝ)) = m := by
    by_cases h3 : l = 3
    · rw [ite_eq_left h3] at hm
      exact ⟨m-3, sub_nonneg.mpr hm, by rw [ite_eq_left h3]; ring⟩
    · rw [ite_eq_right h3] at hm
      exact ⟨0, le_rfl, by rw [ite_eq_right h3, hm]⟩
  obtain ⟨d, hd, heq⟩ := ex
  have endpoint (n : ℝ) (hn : n = 27182 ∨ n = 27183) :
      0 ≤ test l side (n/10000) m x y a v (max 0 (v-y)) := by
    have he := h l side j hl hs hj n r s t u d hn hr hs' ht hu hd
    rw [eq, heq] at he
    exact he
  exact (test_affine l side m x y a v _).interpolate he₁ he₂
    (endpoint _ (.inl rfl)) (endpoint _ (.inr rfl))

end TwoServer.Poly
