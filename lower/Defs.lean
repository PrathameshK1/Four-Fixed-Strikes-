import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shared definitions for the three-strike obstruction. All units are real. -/
namespace Lower
noncomputable section

def c (k s : ℝ) : ℝ := max (s-k) 0

def h (A B C a b d s : ℝ) : ℝ := a * c A s + b * c B s + d * c C s

def clip (D y k : ℝ) : ℝ := min y (max (c D y) k)

def ψ (A B C D a b d y : ℝ) : ℝ :=
  let f := h A B C a b d
  max (max (f (c D y)) (f y))
    (max (max (f (clip D y A)) (f (clip D y B))) (f (clip D y C)))

def Grid (A B C D y : ℝ) : Prop :=
  y = 0 ∨ y = D ∨ y = A ∨ y = B ∨ y = C ∨ y = A+D ∨ y = B+D ∨ y = C+D

def nodes (A B C D : ℝ) : Finset ℝ := {0,D,A,B,C,A+D,B+D,C+D}

@[simp] theorem in_nodes {A B C D y : ℝ} :
    y ∈ nodes A B C D ↔ Grid A B C D y := by simp [nodes,Grid]

structure Quotes where
  bidA : ℝ
  askA : ℝ
  bidB : ℝ
  askB : ℝ
  bidC : ℝ
  askC : ℝ
  widthA : bidA ≤ askA
  widthB : bidB ≤ askB
  widthC : bidC ≤ askC

def side (l u a : ℝ) : ℝ := if 0 ≤ a then a*l else a*u

def rhs (q : Quotes) (a b d : ℝ) : ℝ :=
  side q.bidA q.askA a + side q.bidB q.askB b + side q.bidC q.askC d

abbrev Form := (ℝ → ℝ) → ℝ → ℝ

structure Linear (A B C D : ℝ) (L : Form) : Prop where
  add (f g : ℝ → ℝ) (u v : ℝ) :
    L (fun x => f x + g x) (u+v) = L f u + L g v
  smul (a : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    L (fun x => a * f x) (a*u) = a * L f u
  congr {f g : ℝ → ℝ} {u v : ℝ} :
    (∀ x, Grid A B C D x → f x = g x) → u = v → L f u = L g v

def Tests (A B C D : ℝ) (q : Quotes) (L : Form) : Prop :=
  ∀ a b d : ℝ, rhs q a b d ≤ L (ψ A B C D a b d) (a+b+d)

def StripClosure (A B C D : ℝ) : Prop :=
  ∀ (q : Quotes) (L M N : Form),
    Linear A B C D L → Linear A B C D M → Linear A B C D N →
    (∀ k : ℝ, max (L (c k) 1) (M (c k) 1) ≤ N (c k) 1) →
    (∀ k, Grid A B C D k → N (c k) 1 = max (L (c k) 1) (M (c k) 1)) →
    Tests A B C D q L → Tests A B C D q M → Tests A B C D q N

end
end Lower
