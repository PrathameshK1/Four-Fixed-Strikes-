import four.Calendar
import four.Fatal
import Schedule

/-!
# The four-strike family has exactly the specified first empty face

The theorem below concerns the actual finite closed calibration problem with
a free initial shadow, simultaneous anchor deletions and a recession ray.
The financial interpretation of that finite problem is external.
-/

namespace Four
noncomputable section

def lag (j i : ℕ) : ℝ := if j < i then 1 else 0
def mark (j i : ℕ) : ℝ := if j ≤ i then 1 else 0

theorem limits (j i : ℕ) :
    0 ≤ lag j i ∧ lag j i ≤ mark j i ∧ mark j i ≤ 1 ∧
    mark j i ≤ mark j (i+1) ∧ mark j (i+1) ≤ 1 := by
  unfold lag mark
  split_ifs <;> norm_num
  all_goals omega

theorem moves (j i : ℕ) : lag j (i+1) = mark j i := by
  simp [lag,mark,Nat.lt_succ_iff]

def panel (n j : ℕ) : Path :=
  ⟨126720*n, rowO n 0 0 (mark j 0),
   fun i => piece n i (lag j i) (mark j i) (mark j (i+1))⟩

theorem seed {n j : ℕ} (hj : j < n) : Market n (panel n j) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hx,hz,hu,_,_⟩ := limits j 0
  have hh := piece_open hn (hx.trans hz) hu
  refine ⟨?_,hh.1,?_,hh.2.2,?_,?_,?_⟩
  · change 125120*(n:ℝ) ≤ 126720*n ∧ 126720*(n:ℝ) ≤ 126720*n
    constructor <;> linarith
  · simpa only [panel,piece,Nat.cast_zero,lag,Nat.not_lt_zero,if_false] using hh.2.1
  · intro i hi
    obtain ⟨a,b,c,_,_⟩ := limits j i
    have hn' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    exact piece_core (Nat.cast_nonneg i) hn' a b c _
  · intro i hi
    obtain ⟨a,b,_,d,e⟩ := limits j i
    have hn' : (i:ℝ)+1+1 ≤ n := by exact_mod_cast hi
    simpa only [panel,piece,Nat.cast_add,Nat.cast_one,moves] using
      (piece_link (Nat.cast_nonneg i) hn' a b d e)
  · intro i hi
    obtain ⟨a,b,c,_,_⟩ := limits j i
    have hlast : mark j i = 1 := if_pos (by omega)
    have hn' : (i:ℝ)+1 ≤ n := by exact_mod_cast (le_of_eq hi)
    simpa only [panel,piece,hlast] using
      (piece_cap (Nat.cast_nonneg i) hn' a (b.trans c))

/-- The three anchor calculations for every date, including the opening
and the connecting dates. The recession ray need not be zero. -/
theorem marks {n j : ℕ} (hj : j < n) (i : ℕ) (p : Phase) (hp : present n i p) :
    (date (panel n j) i p).zero = mark j i ∧
    (date (panel n j) i p).low = lag j i ∧ 0 < (date (panel n j) i p).high := by
  have hi : i < n := by cases p <;> simp only [present] at hp <;> omega
  have hn : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  have h0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
  obtain ⟨a,b,c,d,e⟩ := limits j i
  cases p with
  | opening =>
    have : i = 0 := hp
    subst i
    have hl : lag j 0 = 0 := if_neg (by omega)
    rcases tableO _ _ _ _ h0 hn a b c with ⟨_,hz,hlow,_,hhi,_⟩
    simpa only [date,panel,Nat.cast_zero,hl] using And.intro hz (And.intro hlow hhi)
  | f =>
    rcases tableF _ _ _ _ h0 hn a b c with ⟨_,hz,hl,_,hh,_⟩
    exact ⟨hz,hl,hh⟩
  | g =>
    rcases tableG _ _ _ _ h0 hn a b c with ⟨_,hz,hl,_,hh,_⟩
    exact ⟨hz,hl,hh⟩
  | h =>
    rcases tableH _ _ _ _ h0 hn a b c with ⟨_,hz,hl,_,hh,_⟩
    exact ⟨hz,hl,hh⟩
  | i =>
    rcases tableI _ _ _ _ h0 hn a b c with ⟨_,hz,hl,_,hh,_⟩
    exact ⟨hz,hl,hh⟩
  | j =>
    rcases tableJ _ _ _ _ _ h0 hn a b c d e with ⟨_,hz,hl,_,hh,_⟩
    exact ⟨hz,hl,hh⟩

theorem live {n j : ℕ} (hj : j < n) : face n j (panel n j) := by
  refine Delayed.survive (face n) (present n)
    (fun v i t => (date v i t).low) (fun v i t => (date v i t).zero)
    (fun v i t => (date v i t).high) ?_ (n := n) (panel n)
    ?_ ?_ ?_ ?_ j j le_rfl hj
  · intro k v hv hh
    rw [face]
    refine ⟨hv,?_⟩
    intro i t ht
    exact ⟨(hh i t ht).1,fun h => False.elim ((ne_of_gt (hh i t ht).2) (h v hv))⟩
  · intro l hl
    rw [face]
    exact seed hl
  · intro l hl i t ht hi
    exact (marks hl i t ht).1.trans (if_neg (by omega))
  · intro l hl i t ht hi
    change 0 < (date (panel n l) i t).low
    rw [(marks hl i t ht).2.1, lag, if_pos hi]
    norm_num
  · intro l hl i t ht
    exact (marks hl i t ht).2.2

/-- First empty face n. The final survivor has strictly less than full
mass at zero at its last date (mass is normalized here to 6400 n). -/
theorem exact_depth (n : ℕ) (hn : 0 < n) :
    (∀ j < n, ∃ v, face n j v ∧ (v.blk (n-1)).I.zero < 6400*(n:ℝ)) ∧
    ¬ ∃ v, face n n v := by
  refine ⟨?_,fatal n hn⟩
  intro j hj
  refine ⟨panel n j,live hj,?_⟩
  have he : (panel n j |>.blk (n-1)).I.zero = mark j (n-1) :=
    (marks hj (n-1) .i (show n-1 < n by omega)).1
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [he,(limits j (n-1)).2.2.1,h]

#print axioms exact_depth
end
end Four
