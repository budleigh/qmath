module

public import Proofs.Coeff
public import Proofs.Split

@[expose] public section

namespace TwoServer.Poly
open Coeff

-- The same substitutions as Ray, now applied to integer polynomials.
def rays {A : Type} [Add A] [Zero A] (l j : ℕ) (r s t u : A) : A × A × A × A × A :=
  if l = 0 then
    match j with
    | 0 => (r+s+t, t+u+r, r+s, t+u, 0)
    | 1 => (r+s+t, t+u, s, r+t+u, r)
    | _ => (r+s+t, u, r+s, r+t+u, r+t)
  else
    match j with
    | 0 => (r+s, t+u, r, t, 0)
    | 1 => (r+s+t, u, r+s, r+u, r)
    | _ => (r+s+t, u, r, r+s+u, r+s)

abbrev P := Row (Row (Row (Row (Row ℤ))))
def varR : P := ⟨[0, 1]⟩
def varS : P := ⟨[⟨[0, 1]⟩]⟩
def varT : P := ⟨[⟨[⟨[0, 1]⟩]⟩]⟩
def varU : P := ⟨[⟨[⟨[⟨[0, 1]⟩]⟩]⟩]⟩
def varD : P := ⟨[⟨[⟨[⟨[⟨[0, 1]⟩]⟩]⟩]⟩]⟩

def expansion (l j i side : ℕ) (e : P) : P :=
  let p := leaf l j i varR varS varT varU
  let q := rays l j p.1 p.2.1 p.2.2.1 p.2.2.2
  let m := if l = 3 then 3 + varD else OfNat.ofNat l
  test l side e m q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

def pass (l j i : ℕ) : Bool :=
  [0,1,2].all fun side =>
    let p := expansion l j i side 1
    let q := expansion l j i side 0
    check (27182*p - 17182*q) && check (27183*p - 17183*q)

end TwoServer.Poly
