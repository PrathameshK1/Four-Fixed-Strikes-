import shorter.Market
import four.RowI

/-!
# Witness at the last date

The mass at 27 splits across the marks 21 and 27. All other atoms have
upper marks. The parameter z is one until the final witness and zero there.
The calculations hold on the entire interval [0,1].
-/
namespace Shorter
noncomputable section
open Four (Row State Calendar Bid Ask Legal addPoint ray grid rowI tableI curveI)

def terminal (n z : ℝ) : Row :=
  addPoint 0 0 ((21760*n + 384*(n-1))/21 - z) (
  addPoint 6 6 z (
  addPoint 21 21 ((85760*n - 1728*(n-1))/21 + z) (
  addPoint 27 21 (640*n + 32*(n-1) - z) (
  addPoint 27 27 (640*n + 32*(n-1)) (
    ray (6400*n))))))

variable {n z x : ℝ}

theorem terminal_state (hn : 2 ≤ n) (hz : 0 ≤ z) (hu : z ≤ 1) :
    State n (126720*n) (terminal n z) := by
  refine ⟨?_,?_,?_⟩
  · unfold terminal
    refine Legal.add _ _ _ (by decide) (by decide) (by decide) (by linarith) ?_
    refine Legal.add _ _ _ (by decide) (by decide) (by decide) hz ?_
    refine Legal.add _ _ _ (by decide) (by decide) (by decide) (by linarith) ?_
    refine Legal.add _ _ _ (by decide) (by decide) (by decide) (by linarith) ?_
    refine Legal.add _ _ _ (by decide) (by decide) (by decide) (by linarith) ?_
    exact Legal.empty _ (by linarith)
  · norm_num [terminal,addPoint,ray]
    ring
  · norm_num [terminal,addPoint,ray]
    ring

theorem terminal_anchors (hn : 2 ≤ n) (hu : z ≤ 1) :
    (terminal n z).zero = (21760*n + 384*(n-1))/21 - z ∧
    (terminal n z).low = z ∧ 0 < (terminal n z).high ∧
    (terminal n z).excess = 6400*n := by
  norm_num [terminal,addPoint,ray]
  linarith

theorem terminal_prices (hn : 2 ≤ n) (z : ℝ) :
    Bid n (lastBid n) ((terminal n z).F 6) ∧ Ask n (lastAsk n) ((terminal n z).F 21) := by
  norm_num [terminal,addPoint,ray,Bid,Ask,lastBid,lastAsk]
  constructor <;> constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem incoming (hn : 2 ≤ n) (hx : 0 ≤ x) (hz : x ≤ z) (hu : z ≤ 1) :
    Calendar (rowI n (n-2) x z) (terminal n z) := by
  obtain ⟨_,_,_,_,_,ci,_⟩ := tableI n (n-2) x z (by linarith) (by linarith) hx hz hu
  intro k hk
  rw [ci k hk]
  simp only [grid, List.mem_cons, List.not_mem_nil] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  all_goals first | contradiction | (norm_num [curveI,terminal,addPoint,ray] <;> linarith)

end
end Shorter
