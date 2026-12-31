import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three fixed strikes can attain deletion depth two

Formal finite closed calibration example from ThreeStrikes.md, §3.
The adjusted strikes are 3, 6 and 10 with strip width 6. All masses and
prices have been multiplied by 720. Each bid to ask width is 180.
The closed feasible face allows arbitrary nonnegative real atom weights
and excess moments. Settlements use an integer refinement of the
strip endpoints and all quoted strikes. Every calendar knot is tested.
-/

namespace ThreeStrikes
noncomputable section

def grid : List ℕ := [0, 3, 6, 9, 10, 12, 16]
def strikes : List ℕ := [3, 6, 10]

structure Row where
  mass : ℝ
  C : ℕ → ℝ
  F : ℕ → ℝ
  zero : ℝ
  low : ℝ
  high : ℝ
  excess : ℝ

def ray (r : ℝ) : Row := ⟨0, fun _ => r, fun _ => r, 0, 0, 0, r⟩

def addPoint (y s : ℕ) (w : ℝ) (p : Row) : Row :=
  ⟨w+p.mass, fun k => w*((y-k : ℕ) : ℝ)+p.C k, fun k => w*((s-k : ℕ) : ℝ)+p.F k,
    (if y=0 then w else 0)+p.zero, (if y=3 then w else 0)+p.low,
    (if y=16 then w else 0)+p.high, p.excess⟩

inductive Legal : Row → Prop where
  | empty (r : ℝ) : 0 ≤ r → Legal (ray r)
  | add {p : Row} (y s : ℕ) (w : ℝ) :
      y ∈ grid → s ≤ y → y ≤ s+6 → 0 ≤ w → Legal p → Legal (addPoint y s w p)

inductive Day where | o | f | i | k | l

structure Path where
  m : ℝ
  row : Day → Row

def Calendar (p q : Row) : Prop := ∀ k ∈ grid, p.C k ≤ q.C k
def Bid (v x : ℝ) : Prop := v ≤ x ∧ x ≤ v+180
def Ask (v x : ℝ) : Prop := v-180 ≤ x ∧ x ≤ v

structure Market (v : Path) : Prop where
  initial : 8220 ≤ v.m ∧ v.m ≤ 8400
  legal : ∀ t, Legal (v.row t)
  mass : ∀ t, (v.row t).mass = 720
  mean : ∀ t, (v.row t).C 0 = v.m
  ofc : Calendar (v.row .o) (v.row .f)
  fic : Calendar (v.row .f) (v.row .i)
  ikc : Calendar (v.row .i) (v.row .k)
  klc : Calendar (v.row .k) (v.row .l)
  ob : Bid 2880 ((v.row .o).F 6)
  oa : Ask 4080 ((v.row .o).F 3)
  fb : Bid 5520 ((v.row .f).F 3)
  fa : Ask 720 ((v.row .f).F 10)
  ia : Ask 1920 ((v.row .i).F 3)
  kb : Bid 3432 ((v.row .k).F 6)
  ka : Ask 720 ((v.row .k).F 10)
  la : Ask 2028 ((v.row .l).F 3)

/-- Both endpoint deletions are tested simultaneously at every date. -/
def face : ℕ → Path → Prop
  | 0, v => Market v
  | n+1, v => face n v ∧ ∀ t : Day,
      ((∀ u, face n u → (u.row t).low = 0) → (v.row t).zero = 0) ∧
      ((∀ u, face n u → (u.row t).high = 0) → (v.row t).excess = 0)

variable {p : Row} {v : Path}

/-- The two anchored chords and the first two call identities. -/
theorem shape (h : Legal p) :
    0 ≤ p.low ∧
    3*p.C 3 + 3*p.low ≤ 2*p.C 0 + p.C 9 ∧
    3*p.C 6 + 3*p.low ≤ p.C 0 + 2*p.C 9 ∧
    p.C 3 = p.C 0 - 3*p.mass + 3*p.zero ∧
    p.C 6 = p.C 0 - 6*p.mass + 6*p.zero + 3*p.low ∧
    p.C 0 - 9*p.mass ≤ p.C 9 := by
  induction h with
  | empty r _ => simp only [ray]; constructor <;> [exact le_rfl; repeat' constructor] <;> linarith
  | add y s w hy _ _ hw _ ih =>
    obtain ⟨hl,ha,hb,hc,hd,he⟩ := ih
    simp [grid] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [addPoint] <;> repeat' constructor
    all_goals linarith only [hl,ha,hb,hc,hd,he,hw]

theorem cap (h : Legal p) : p.C 9 ≤ p.F 3 := by
  induction h with
  | empty => exact le_rfl
  | add y s w _ _ hys hw _ ih =>
    have hb : ((y-9 : ℕ) : ℝ) ≤ ((s-3 : ℕ) : ℝ) := by
      exact_mod_cast (show y-9 ≤ s-3 by omega)
    exact add_le_add (mul_le_mul_of_nonneg_left hb hw) ih

theorem vertical (h : Legal p) {k : ℕ} (hk : k ≤ 10) :
    p.F k-p.F 10 ≤ p.C k-p.C 10 := by
  induction h with
  | empty => exact le_refl _
  | add y s w _ hsy _ hw _ ih =>
    have hn : (s-k)+(y-10) ≤ (y-k)+(s-10) := by omega
    have hb : ((s-k : ℕ) : ℝ)+((y-10 : ℕ) : ℝ) ≤
        ((y-k : ℕ) : ℝ)+((s-10 : ℕ) : ℝ) := by exact_mod_cast hn
    simp only [addPoint]
    linarith only [ih, mul_le_mul_of_nonneg_left hb hw]

theorem opening (h : Legal p) :
    2*p.C 9 - 3*p.C 10 ≤ 2*p.F 3 - 3*p.F 6 := by
  induction h with
  | empty => exact le_refl _
  | add y s w _ hsy hys hw _ ih =>
    have hn : 2*(y-9)+3*(s-6) ≤ 2*(s-3)+3*(y-10) := by omega
    have hb : 2*((y-9 : ℕ) : ℝ)+3*((s-6 : ℕ) : ℝ) ≤
        2*((s-3 : ℕ) : ℝ)+3*((y-10 : ℕ) : ℝ) := by exact_mod_cast hn
    simp only [addPoint]
    linarith only [ih, mul_le_mul_of_nonneg_left hb hw]

private theorem k9 : 9 ∈ grid := by simp [grid]
private theorem k10 : 10 ∈ grid := by simp [grid]

theorem start (h : Market v) : 2*v.m-12480 ≤ 3*(v.row .o).C 10 := by
  obtain ⟨_,_,_,_,_,hi⟩ := shape (h.legal .o)
  linarith only [hi, h.mass .o, h.mean .o, opening (h.legal .o), h.ob.1, h.oa.2]

theorem first_lock (h : Market v) :
    (v.row .f).low = 0 ∧ 9*(v.row .f).zero = 8400-v.m := by
  obtain ⟨hl,ha,_,hc,_,_⟩ := shape (h.legal .f)
  have hx := vertical (h.legal .f) (show 3 ≤ 10 by decide)
  constructor <;> linarith only [hl,ha,hc,hx,h.fb.1,h.fa.2,h.mass .f,h.mean .f,
    start h,h.ofc _ k10,h.fic _ k9,cap (h.legal .i),h.ia.2]

theorem pinned (h : face 1 v) : v.m = 8400 := by
  rw [face] at h
  have hz := (h.2 .f).1 (fun _ hu => (first_lock hu).1)
  linarith only [hz,(first_lock h.1).2]

theorem second_lock (h : face 1 v) :
    (v.row .k).low = 0 ∧ (v.row .k).zero = 12 := by
  have hm := pinned h
  rw [face] at h
  have a : Market v := h.1
  obtain ⟨hl,_,hb,_,hd,_⟩ := shape (a.legal .k)
  have hx := vertical (a.legal .k) (show 6 ≤ 10 by decide)
  constructor <;> linarith only [hl,hb,hd,hm,hx,a.kb.1,a.ka.2,a.mass .k,a.mean .k,
    start a,a.ofc _ k10,a.fic _ k10,a.ikc _ k10,a.klc _ k9,cap (a.legal .l),a.la.2]

theorem fatal : ¬ ∃ v, face 2 v := by
  rintro ⟨v,h⟩
  rw [face] at h
  have hz := (h.2 .k).1 (fun _ hu => (second_lock hu).1)
  linarith only [hz, (second_lock h.1).2]

/- Every tuple is a shadow, settlement and nonnegative weight. -/
abbrev Atom := ℕ × ℕ × ℕ

def sumRow : List Atom → Row
  | [] => ray 0
  | (y,s,w)::xs => addPoint y s w (sumRow xs)

def allowed (a : Atom) := a.1 ∈ grid ∧ a.2.1 ≤ a.1 ∧ a.1 ≤ a.2.1+6

theorem legal_sum (xs : List Atom) (h : ∀ a ∈ xs, allowed a) : Legal (sumRow xs) := by
  induction xs with
  | nil => exact .empty 0 le_rfl
  | cons a xs ih =>
    obtain ⟨y,s,w⟩ := a
    obtain ⟨hy,hs,hd⟩ := h (y,s,w) (by simp)
    exact .add y s w hy hs hd (Nat.cast_nonneg _) (ih (fun b hb => h b (by simp [hb])))

def base : Day → List Atom
  | .o => [(9,3,240), (10,4,120), (10,10,120), (16,16,240)]
  | .f => [(9,9,240), (10,10,240), (16,10,120), (16,16,120)]
  | .i => [(9,3,240), (10,4,240), (16,10,240)]
  | .k => [(0,0,12), (9,9,120), (10,10,348), (16,10,120), (16,16,120)]
  | .l => [(0,0,12), (9,3,120), (10,4,348), (16,10,240)]

def lowerMean : Day → List Atom
  | .o => [(9,3,258), (10,4,93), (10,10,135), (16,16,234)]
  | .f => [(0,0,6), (9,9,198), (10,10,282), (16,10,114), (16,16,120)]
  | .i => [(0,0,6), (9,3,198), (10,4,282), (16,10,234)]
  | .k => [(0,0,16), (3,3,3), (9,9,77), (10,10,390), (16,10,114), (16,16,120)]
  | .l => [(0,0,16), (3,0,3), (9,3,77), (10,4,390), (16,10,234)]

def reference : Path := ⟨8400, fun d => sumRow (base d)⟩
def alternate : Path := ⟨8346, fun d => sumRow (lowerMean d)⟩

set_option maxHeartbeats 1800000 in
theorem reference_market : Market reference := by
  constructor
  · norm_num [reference]
  · intro t
    apply legal_sum
    cases t <;> norm_num [base, allowed, grid]
  · intro t; cases t <;> norm_num [reference, base, sumRow, addPoint, ray]
  · intro t; cases t <;> norm_num [reference, base, sumRow, addPoint, ray]
  all_goals norm_num [reference, base, Calendar, grid, Bid, Ask, sumRow, addPoint, ray]

set_option maxHeartbeats 1800000 in
theorem alternate_market : Market alternate := by
  constructor
  · norm_num [alternate]
  · intro t
    apply legal_sum
    cases t <;> norm_num [lowerMean, allowed, grid]
  · intro t; cases t <;> norm_num [alternate, lowerMean, sumRow, addPoint, ray]
  · intro t; cases t <;> norm_num [alternate, lowerMean, sumRow, addPoint, ray]
  all_goals norm_num [alternate, lowerMean, Calendar, grid, Bid, Ask, sumRow, addPoint, ray]

theorem live : face 1 reference := by
  rw [face]
  refine ⟨reference_market, ?_⟩
  intro t
  constructor
  · intro h
    have hh := h alternate alternate_market
    cases t <;> norm_num [reference, alternate, base, lowerMean, sumRow, addPoint, ray] at hh ⊢
  · intro _
    cases t <;> rfl

theorem exact_depth :
    (∀ j < 2, ∃ v, face j v ∧ (v.row .l).zero < 720) ∧ ¬ ∃ v, face 2 v := by
  refine ⟨?_,fatal⟩
  intro j hj
  refine ⟨reference, ?_, ?_⟩
  · have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl | rfl
    · exact reference_market
    · exact live
  · norm_num [reference, base, sumRow, addPoint, ray]

#print axioms exact_depth
end
end ThreeStrikes
