import shorter.Flex

/-! Survival under a common, finite, exogenously fixed upper node. -/
namespace Shorter.Capped
noncomputable section
open Four (Row rowF rowO rowG rowH rowI rowJ piece addPoint ray)

variable {a h : ℝ} {n j : ℕ}

def sufficient (h : ℝ) (n : ℕ) (a : ℝ) (j : ℕ) : Prop :=
  6400*(n:ℝ) ≤ h * (1280*n + 64 - z a j 0)

private def Tall (p : Row) (n x z z₀ : ℝ) : Prop :=
  p.zero = z ∧ p.low = x ∧ p.excess ≤ 6400*n ∧ 1280*n+64-z₀ ≤ p.high

private lemma tall_G {n i x z t b : ℝ} (hx : x/2+z ≤ 64*i+b) :
    Tall (rowG n i x z) n x z b ∧ Tall (rowH n i x z) n x z b ∧
    Tall (rowI n i x z) n x z b ∧ Tall (rowJ n i x z t) n x z b := by
  simp only [Tall,rowG,rowH,rowI,rowJ,addPoint,ray]
  norm_num
  repeat' apply And.intro
  all_goals linarith

private lemma tall_O {n z : ℝ} (hn : 2 ≤ n) (hz : 0 ≤ z) :
    Tall (shave (640*n) (rowO n 0 0 z)) n 0 z z ∧
    Tall (shave (640*n) (rowF n 0 0 z)) n 0 z z := by
  simp only [Tall,shave,rowO,rowF,addPoint,ray]
  norm_num
  constructor <;> constructor <;> linarith

private lemma tall_F {n i x z b : ℝ} (hi : 1 ≤ i) (hb : 0 ≤ b) :
    Tall (rowF n i x z) n x z b := by
  simp only [Tall,rowF,addPoint,ray]
  norm_num
  linarith

set_option maxHeartbeats 400000 in
theorem inventory (hn : 2 ≤ n) (ha : 0 < a) (hu : a ≤ 1) (i : ℕ) (t : Phase)
    (ht : present n i t) :
    let p := date (candidate n j a) i t
    (i < j → j < n → p.zero = 0) ∧ p.low = x a j i ∧
    p.excess ≤ 6400*(n:ℝ) ∧ 1280*(n:ℝ) + 64 - z a j 0 ≤ p.high := by
  have hr : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hx,hz,hu',_,_⟩ := limits ha hu j i
  have hw := ((limits ha hu j 0).1.trans (limits ha hu j 0).2.1)
  have gz : i < j → j < n → z a j i = 0 := fun h _ => if_pos h
  have gx : (x a j i)/2 + z a j i ≤ 64*(i:ℝ)+z a j 0 := by
    by_cases e : i = 0
    · subst i
      simp [x]
    · have hi : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
      linarith
  cases t with
  | k =>
    change i = n-1 at ht
    subst i
    have g : 1280*(n:ℝ) + 64 - z a j 0 ≤ 1280*n+64*((n:ℝ)-1)-x a j (n-1) := by
      by_cases e : n = 2
      · subst n
        norm_num [x]
      · have g3 : 3 ≤ (n:ℝ) := by exact_mod_cast (show 3 ≤ n by omega)
        linarith
    norm_num [candidate,date,terminal,addPoint,ray]
    refine ⟨?_,?_⟩
    · omega
    · linarith
  | old t =>
    have aux : Tall (date (candidate n j a) i (.old t)) n (x a j i) (z a j i) (z a j 0) := by
      have g := tall_G (n:=n) (t:=z a j (i+1)) gx
      cases t with
      | opening =>
        change i = 0 at ht
        subst i
        exact (tall_O hr hw).1
      | f =>
        by_cases e : i = 0
        · subst i
          simpa only [candidate,date,trim,raw,Four.date,piece,Nat.cast_zero,x,if_pos rfl,if_true]
            using (tall_O hr hw).2
        · have hi : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
          simp only [candidate,date,trim,raw,Four.date,piece,if_neg e]
          exact tall_F hi hw
      | g => exact g.1
      | h => exact g.2.1
      | i => exact g.2.2.1
      | j => exact g.2.2.2
    exact ⟨fun hi hj => aux.1.trans (gz hi hj),aux.2⟩

theorem entry (hh : 0 < h) (hn : 2 ≤ n) (ha : 0 < a) (hu : a ≤ 1)
    (hj : j < n) (hs : sufficient h n a j) : start h n (candidate n j a) := by
  refine ⟨market hn hj ha hu,?_⟩
  intro i t ht
  obtain ⟨_,_,e,b⟩ := inventory (j:=j) hn ha hu i t ht
  exact e.trans (hs.trans (mul_le_mul_of_nonneg_left b hh.le))

lemma mark_pos (ha : 0 < a) {i j : ℕ} (he : j < i) : 0 < x a j i := by
  cases i with
  | zero => omega
  | succ k =>
    rw [x,z,if_neg (by omega)]
    split <;> linarith

/-- At the boundary we start with j=1 instead of j=0. -/
theorem survive (hh : 0 < h) (hn : 2 ≤ n) (ha : 0 < a) (hu : a ≤ 1)
    (b : ℕ) (hs : ∀ j, b ≤ j → sufficient h n a j) (r j : ℕ)
    (hr : b+r ≤ j) (hj : j < n) :
    stage h n r (candidate n j a) := by
  induction r generalizing j with
  | zero => exact entry hh hn ha hu hj (hs j hr)
  | succ r ih =>
    refine ⟨ih j (by omega) hj,?_⟩
    intro i t ht killed
    by_cases e : i < j
    · exact (inventory hn ha hu i t ht).1 e hj
    · have low := killed (candidate n (b+r) a) (ih (b+r) le_rfl (by omega))
      rw [(inventory hn ha hu i t ht).2.1] at low
      exact False.elim ((mark_pos ha (show b+r < i by omega)).ne' low)

end
end Shorter.Capped
