module

public import Proofs.Bridge
public import Proofs.Potential

@[expose] public section

/-! Finite averages for evaluating a strategy. One epoch consists of an
optional update at c and one update at b or a. Only the legs a and b
are inverted, so the same formulas can be evaluated when w c = 0. -/

noncomputable section
namespace TwoServer

structure Labels where
  c : Site
  a : Site
  b : Site
  ca : c ≠ a
  cb : c ≠ b
  ab : a ≠ b

namespace Labels

variable (s : Labels)

theorem cases (i : Site) : i = s.c ∨ i = s.a ∨ i = s.b := by
  have h : ∀ c a b i : Site, c ≠ a → c ≠ b → a ≠ b → i = c ∨ i = a ∨ i = b := by decide
  exact h _ _ _ _ s.ca s.cb s.ab

def weightSum (w : Work) := 1 / w s.a + 1 / w s.b

def beta (w : Work) := (1 / w s.b) / s.weightSum w

def prob (w : Work) := 1 / (1 + w s.c * s.weightSum w)

def rate (w : Work) := 1 - (s.prob w * s.beta w) ^ 2

def mix (t x y : ℝ) := t * x + (1 - t) * y

def pair (w : Work) (F : Work → ℝ) (V : Work) :=
  mix (s.beta w) (F (update w s.b V)) (F (update w s.a V))

def tick (w : Work) (F : Work → ℝ) (V : Work) :=
  mix (s.prob w) (s.pair w F (update w s.c V)) (s.pair w F V)

/-- After n pairs of epochs, return the expected value of coordinate zero. -/
def approx (w : Work) : ℕ → Work → ℝ
  | 0 => fun V => V 0
  | n + 1 => s.tick w (s.tick w (approx w n))

def err (w : Work) (n : ℕ) := 2 * (∑ j, w j) * s.rate w ^ n

def gain (w : Work) (n : ℕ) (V : Work) (j : Site) :=
  (s.approx w n (update w j V) - s.approx w n V) / w j

def scale (w : Work) (n : ℕ) :=
  max (1 / 2 : ℝ) (s.gain w n (Potential.history w s.a []) s.a)

/-- Approximate prefix marginals. Use residual mass at c, even when w c = 0. -/
def estimate (w : Work) (n : ℕ) (i : Site) : Online.Plan :=
  fun h j =>
    let q := fun r => s.gain w n (Potential.history w i h) r / s.scale w n
    if j = s.c then 1 - q s.a - q s.b else q j

def radius (w : Work) (n : ℕ) := 8 * s.err w n / w s.a

/-- An error certificate for one valid plan at all prefixes and depths. -/
def Certifies (w : Work) (i : Site) (p : Online.Plan) : Prop :=
  ∀ n h j, |s.estimate w n i h j - p h j| ≤ s.radius w n

end Labels
end TwoServer
