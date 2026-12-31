import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# A closed calibration family using four adjusted call strikes

The shadow price y and adjusted settlement s satisfy (y−6)⁺ ≤ s ≤ y.
The grid consists of 0, 6 and k, k+6 for each adjusted call strike k.
At the smallest and largest positive shadow nodes, 6 and 27, we record
the two anchor masses. The recession ray is allowed. The total mass is
6400*n, and prices are scaled by that same factor. Hence a quarter-unit
quote interval has width 1600*n, and the terminal downward shift is 1.
Blocks are numbered 0,...,n−1. The integer grid for s refines the endpoints and the quoted strikes in each settlement strip.
-/
namespace Four

def grid : List ℕ := [0,6,12,14,18,20,21,24,27]
def strikes : List ℕ := [6,14,18,21]

structure Row where
  mass : ℝ
  C : ℕ → ℝ
  F : ℕ → ℝ
  zero : ℝ
  low : ℝ
  high : ℝ
  excess : ℝ

def ray (r : ℝ) : Row := ⟨0, fun _ => r, fun _ => r, 0,0,0,r⟩

def addPoint (y s : ℕ) (u : ℝ) (p : Row) : Row :=
  ⟨u+p.mass, fun k => u*((y-k:ℕ):ℝ)+p.C k, fun k => u*((s-k:ℕ):ℝ)+p.F k,
    (if y=0 then u else 0)+p.zero,
    (if y=6 then u else 0)+p.low,
    (if y=27 then u else 0)+p.high, p.excess⟩

inductive Legal : Row → Prop where
  | empty (r : ℝ) : 0 ≤ r → Legal (ray r)
  | add {p : Row} (y s : ℕ) (u : ℝ) :
      y ∈ grid → s ≤ y → y ≤ s+6 → 0 ≤ u → Legal p → Legal (addPoint y s u p)

def State (n m : ℝ) (p : Row) : Prop :=
  Legal p ∧ p.mass = 6400*n ∧ p.C 0 = m

def Calendar (p q : Row) : Prop := ∀ k ∈ grid, p.C k ≤ q.C k

def Bid (n v p : ℝ) := v ≤ p ∧ p ≤ v+1600*n
def Ask (n v p : ℝ) := v-1600*n ≤ p ∧ p ≤ v

def inlet (n i : ℝ) := 24320*n + 256*i
def outlet (n i : ℝ) := 16640*n + 384*i
def relay (n i : ℝ) := 14080*n + 384*(i+1)

structure Block where
  F : Row
  G : Row
  H : Row
  I : Row
  J : Row

structure Path where
  m : ℝ
  O : Row
  blk : ℕ → Block

structure Core (n i m : ℝ) (w : Block) : Prop where
  sf : State n m w.F
  sg : State n m w.G
  sh : State n m w.H
  si : State n m w.I
  fg : Calendar w.F w.G
  gh : Calendar w.G w.H
  hi : Calendar w.H w.I
  fb : Bid n (84480*n-192*i) (w.F.F 6)
  fa : Ask n (35840*n-192*i) (w.F.F 14)
  ga : Ask n (20480*n+576*i+192) (w.G.F 14)
  gb : Bid n (14080*n+384*(i+1)) (w.G.F 18)
  ha : Ask n (61440*n-576*i-1536) (w.H.F 6)
  hb : Bid n (15360*n-64*i-768) (w.H.F 18)
  ht : Ask n (6400*n) (w.H.F 21)
  ia : Ask n (outlet n i) (w.I.F 14)

structure Link (n i m : ℝ) (w : Block) (next : Row) : Prop where
  sj : State n m w.J
  ij : Calendar w.I w.J
  jf : Calendar w.J next
  jb : Bid n (20480*n+64*(i+1)) (w.J.F 18)
  ja : Ask n (10240*n+192*(i+1)) (w.J.F 21)

structure Market (n : ℕ) (v : Path) : Prop where
  initial : 125120*(n:ℝ) ≤ v.m ∧ v.m ≤ 126720*(n:ℝ)
  so : State n v.m v.O
  start : Calendar v.O (v.blk 0).F
  first : Bid n (inlet n 0) (v.O.F 18)
  core : ∀ i : ℕ, i<n → Core n i v.m (v.blk i)
  link : ∀ i : ℕ, i+1<n → Link n i v.m (v.blk i) (v.blk (i+1)).F
  cap : ∀ i : ℕ, i+1=n → Ask n (10240*n + 192*(i+1) - 1) ((v.blk i).I.F 18)

inductive Phase where | opening | f | g | h | i | j

def present (n i : ℕ) : Phase → Prop
  | .opening => i=0
  | .j => i+1<n
  | _ => i<n

def date (v : Path) (i : ℕ) : Phase → Row
  | .opening => v.O
  | .f => (v.blk i).F
  | .g => (v.blk i).G
  | .h => (v.blk i).H
  | .i => (v.blk i).I
  | .j => (v.blk i).J

/-- The simultaneous lower and upper anchor deletion in Liu's Proposition 37.1. -/
def face (n : ℕ) : ℕ → Path → Prop
  | 0, v => Market n v
  | j+1, v => face n j v ∧ ∀ (i : ℕ) (t : Phase), present n i t →
    ((∀ u, face n j u → (date u i t).low = 0) → (date v i t).zero = 0) ∧
    ((∀ u, face n j u → (date u i t).high = 0) → (date v i t).excess = 0)

theorem earlier {n j k : ℕ} {v : Path} (hj : j ≤ k) (h : face n k v) : face n j v := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j; exact h
  | succ k ih =>
    rcases eq_or_lt_of_le hj with he|he
    · rw [he]; exact h
    · rw [face] at h; exact ih (by omega) h.1

end Four
