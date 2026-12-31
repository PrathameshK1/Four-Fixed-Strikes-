import shorter.Terminal
import four.Final

/-!
# Simultaneous survival through the penultimate round

Use the original panel for the retained prefix. At the last date the lower
anchor equals lag j (n−1), so any earlier deletion there is blocked by a
survivor with positive lower anchor.
-/
namespace Shorter
noncomputable section
open Four (lag mark limits)

def panel (n j : ℕ) : Path := ⟨Four.panel n j, terminal n (lag j (n-1))⟩

variable {n j : ℕ}

theorem seed (hn : 2 ≤ n) (hj : j < n) : Market n (panel n j) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e : lag j (n-1) = mark j (n-2) := by
    rw [← Four.moves, show n-2+1 = n-1 by omega]
  obtain ⟨hx,hz,hu,_,_⟩ := limits j (n-2)
  apply Market.of_prefix (Four.seed hj)
  · simp [Listed,date,panel,Four.panel,book,Quote.holds,e]
    exact ⟨terminal_state h (hx.trans hz) hu,terminal_prices h _⟩
  · simpa only [panel,Four.panel,Four.piece,e,Nat.cast_sub hn,Nat.cast_ofNat] using
      (incoming h hx hz hu)

theorem anchors (hn : 2 ≤ n) (hj : j < n) (i : ℕ) (t : Phase) (ht : present n i t) :
    (i < j → (date (panel n j) i t).zero = 0) ∧
    (date (panel n j) i t).low = lag j i ∧ 0 < (date (panel n j) i t).high := by
  cases t with
  | old t =>
    have hp : Four.present n i t := by
      cases t <;> simp only [present,Four.present] at ht ⊢ <;> omega
    obtain ⟨h0,hl,hh⟩ := Four.marks hj i t hp
    exact ⟨fun hi => h0.trans (if_neg (by omega)),hl,hh⟩
  | k =>
    change i = n-1 at ht
    subst i
    obtain ⟨a,b,c,_,_⟩ := limits j (n-1)
    have h : (2:ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨_,hl,hh,_⟩ := terminal_anchors h (b.trans c)
    exact ⟨fun hi => by omega,hl,hh⟩

theorem live (hn : 2 ≤ n) (hj : j < n) : face n j (panel n j) := by
  refine Delayed.survive (face n) (present n)
    (fun v i t => (date v i t).low) (fun v i t => (date v i t).zero)
    (fun v i t => (date v i t).high) ?_ (n := n) (panel n)
    ?_ ?_ ?_ ?_ j j le_rfl hj
  · intro k v hv hh
    refine ⟨hv,?_⟩
    intro i t ht
    exact ⟨(hh i t ht).1,fun h => False.elim ((ne_of_gt (hh i t ht).2) (h v hv))⟩
  · exact fun _ hl => seed hn hl
  · exact fun _ hl i t ht => (anchors hn hl i t ht).1
  · intro l hl i t ht hi
    change 0 < (date (panel n l) i t).low
    rw [(anchors hn hl i t ht).2.1, lag, if_pos hi]
    norm_num
  · exact fun _ hl i t ht => (anchors hn hl i t ht).2.2

theorem survives (hn : 2 ≤ n) (hj : j < n) :
    ∃ v, face n j v ∧ v.K.zero < 6400*(n:ℝ) := by
  refine ⟨panel n j,live hn hj,?_⟩
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hx,hz,hu,_,_⟩ := limits j (n-1)
  change (terminal n (lag j (n-1))).zero < 6400*(n:ℝ)
  rw [(terminal_anchors h (hz.trans hu)).1]
  linarith

end
end Shorter
