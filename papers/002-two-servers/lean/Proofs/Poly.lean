module

public import Proofs.Terminal

@[expose] public section
noncomputable section
namespace TwoServer
namespace Poly

/-- Homogeneous cleared terminal test, for 0, 1, 2 or at least 3 full cycles.
x,y are weights, u is the final gap, v the period remainder, Z its excess over y.
The three alternatives encode the bends on the target side. -/
def test {A : Type} [Add A] [Sub A] [Mul A] [OfNat A 2] [OfNat A 3] [OfNat A 4] [OfNat A 1]
    (level side : ℕ) (E m x y u v Z : A) : A :=
  let S := x+y
  let T := m*S+u+v
  let B := (2*T+x)*(2*T+y)
  let G := 4*m*(T*S+x*y)
  let P := E*(B+G)
  let Q := 3*B-G
  let D := (T+x)*(T+y)
  let M := S*T+x*x
  let F := v*T+x*Z
  let H := T*T
  let num := match level with
    | 0 => F
    | 1 => M*H+D*F
    | 2 => M*(H+D)*H+D*D*F
    | _ => M*(P-Q)*H+P*F*(S*T+x*y)
  let den := match level with
    | 0 => H
    | 1 => H*H
    | 2 => H*H*H
    | _ => Q*(S*T+x*y)*H
  let A₀ := match side with
    | 0 => x*(T+x-u)
    | 1 => y*(T+x)
    | _ => y*T+x*(x-u)
  let C := E-1
  (T+y)*num*S*(T+x) + ((E*u-C*T)*S*(T+x) - C*x*y*(T+x) - C*x*x*u + S*A₀)*den

def Certified : Prop :=
  ∀ (level side : ℕ), level ≤ 3 → side ≤ 2 →
    ∀ (E m x y u v : ℝ), 27182/10000 ≤ E → E ≤ 27183/10000 →
    (if level = 3 then 3 ≤ m else m = (level:ℝ)) →
    0 ≤ x → 0 ≤ y → 0 ≤ u → u ≤ x → 0 ≤ v → v ≤ x+y →
    x ≤ m*(x+y)+u+v → y ≤ m*(x+y)+u+v →
    0 ≤ test level side E m x y u v (max 0 (v-y))

end Poly
end TwoServer
