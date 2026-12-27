module

public import Proofs.Terminal
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! A rational lower bound on the ramp growth per period, using
`2*x/(x+2) ≤ log (1+x)` for both the product and its residual exponent. -/

noncomputable section
namespace TwoServer

theorem exp_bracket :
    (27182:ℝ)/10000 ≤ Real.exp 1 ∧ Real.exp 1 ≤ (27183:ℝ)/10000 := by
  constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

theorem exp_bound (i k : ℝ) (m : ℕ) (hi : 0 < i) (hk : 0 < k)
    (hm : (m:ℝ)*(i+k) ≤ 1) :
    0 < 3*((2+i)*(2+k)) - 4*(m:ℝ)*(i+k+i*k) ∧
    Real.exp 1 * ((2+i)*(2+k) + 4*(m:ℝ)*(i+k+i*k)) ≤
      ((1+i)*(1+k))^m * (3*((2+i)*(2+k)) - 4*(m:ℝ)*(i+k+i*k)) := by
  let B := (2+i)*(2+k)
  let G := 4*(m:ℝ)*(i+k+i*k)
  let L := G/B
  have hB : 0 < B := by unfold B; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have ident : L = (m:ℝ)*(2*i/(i+2) + 2*k/(k+2)) := by
    unfold L G B
    field_simp
    ring
  have hL₀ : 0 ≤ L := div_nonneg hG hB.le
  have hL : L ≤ 1 := by
    rw [ident]
    apply le_trans _ hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add
    · rw [div_le_iff₀ (by positivity : 0 < i+2)]
      nlinarith
    · rw [div_le_iff₀ (by positivity : 0 < k+2)]
      nlinarith
  have hGB : G ≤ B := by simpa using (div_le_iff₀ hB).mp hL
  have hprod : Real.exp L ≤ ((1+i)*(1+k))^m := by
    have hlog := add_le_add (Real.le_log_one_add_of_nonneg hi.le)
      (Real.le_log_one_add_of_nonneg hk.le)
    have hpow := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) m))
    rw [ident]
    rw [Real.exp_natCast_mul m (Real.log (1+i) + Real.log (1+k)), Real.exp_add,
      Real.exp_log (by positivity : 0 < 1+i), Real.exp_log (by positivity : 0 < 1+k)] at hpow
    exact hpow
  have hres : Real.exp (1-L) ≤ (3*B-G)/(B+G) := by
    let x := 2*(1-L)/(1+L)
    have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hL)) (by positivity)
    have hx₁ : 2*x/(x+2) = 1-L := by
      rw [div_eq_iff (by positivity : x+2 ≠ 0)]
      unfold x
      field_simp
      ring
    have hx₂ : 1+x = (3*B-G)/(B+G) := by
      unfold x L
      field_simp
      ring
    have he := Real.exp_le_exp.mpr (Real.le_log_one_add_of_nonneg hx)
    rwa [Real.exp_log (by positivity : 0 < 1+x), hx₁, hx₂] at he
  change 0 < 3*B-G ∧ Real.exp 1 * (B+G) ≤ ((1+i)*(1+k))^m * (3*B-G)
  refine ⟨by linarith, ?_⟩
  have hp : 0 < B+G := by positivity
  rw [show Real.exp 1 = Real.exp L * Real.exp (1-L) by
        rw [← Real.exp_add]; ring_nf, mul_assoc]
  exact mul_le_mul hprod ((le_div_iff₀ hp).mp hres) (by positivity) (by positivity)

end TwoServer
