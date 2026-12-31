import four.RowO
import four.RowF
import four.RowG
import four.RowH
import four.RowI
import four.RowJ

/-! All comparisons use the same real variables. The open face witnesses
will specialize these to the zero/one step functions in Final.lean. -/
namespace Four
noncomputable section

def piece (n i x z t : ℝ) : Block :=
  ⟨rowF n i x z, rowG n i x z, rowH n i x z, rowI n i x z, rowJ n i x z t⟩

variable {n i x z t : ℝ}

private theorem compare {p q : Row} {f g : ℕ → ℝ}
    (hp : ∀ k ∈ grid, p.C k = f k) (hq : ∀ k ∈ grid, q.C k = g k)
    (hr : ∀ k ∈ grid, f k ≤ g k) : Calendar p q := by
  intro k hk
  rw [hp k hk, hq k hk]
  exact hr k hk

private theorem coreComparison (hx : 0 ≤ x) (hz : x ≤ z) (hu : z ≤ 1) (n i : ℝ) :
    (∀ k ∈ grid, curveF n i x z k ≤ curveG n i x z k) ∧
    (∀ k ∈ grid, curveG n i x z k ≤ curveH n i x z k) ∧
    (∀ k ∈ grid, curveH n i x z k ≤ curveI n i x z k) := by
  refine ⟨?_,?_,?_⟩ <;> intro k hk <;>
    simp only [grid,List.mem_cons,List.not_mem_nil] at hk <;>
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  all_goals first | contradiction | (norm_num [curveF,curveG,curveH,curveI] <;> linarith)

private theorem bridgeComparison (hx : 0 ≤ x) (hz : x ≤ z)
    (ht : z ≤ t) (hu : t ≤ 1) (n i : ℝ) :
    (∀ k ∈ grid, curveI n i x z k ≤ curveJ n i x z t k) ∧
    (∀ k ∈ grid, curveJ n i x z t k ≤ curveF n (i+1) z t k) := by
  constructor <;> intro k hk <;>
    simp only [grid,List.mem_cons,List.not_mem_nil] at hk <;>
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
  all_goals first | contradiction | (norm_num [curveI,curveJ,curveF] <;> linarith)

theorem piece_core (hi : 0 ≤ i) (hn : i+1 ≤ n)
    (hx : 0 ≤ x) (hz : x ≤ z) (hu : z ≤ 1) (t : ℝ) :
    Core n i (126720*n) (piece n i x z t) := by
  rcases tableF n i x z hi hn hx hz hu with ⟨sf,_,_,_,_,cf,f6,f14⟩
  rcases tableG n i x z hi hn hx hz hu with ⟨sg,_,_,_,_,cg,g14,g18⟩
  rcases tableH n i x z hi hn hx hz hu with ⟨sh,_,_,_,_,ch,h6,h18,h21⟩
  rcases tableI n i x z hi hn hx hz hu with ⟨si,_,_,_,_,ci,i14,_⟩
  obtain ⟨fg,gh,hii⟩ := coreComparison hx hz hu n i
  refine ⟨sf,sg,sh,si,compare cf cg fg,compare cg ch gh,compare ch ci hii,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [piece,Bid,Ask,outlet]
  all_goals constructor <;> linarith only [hi,hn,f6,f14,g14,g18,h6,h18,h21,i14]

theorem piece_link (hi : 0 ≤ i) (hn : i+1+1 ≤ n)
    (hx : 0 ≤ x) (hz : x ≤ z) (ht : z ≤ t) (hu : t ≤ 1) :
    Link n i (126720*n) (piece n i x z t) (rowF n (i+1) z t) := by
  have hn' : i+1 ≤ n := by linarith
  have hz' := ht.trans hu
  rcases tableI n i x z hi hn' hx hz hz' with ⟨_,_,_,_,_,ci,_⟩
  rcases tableJ n i x z t hi hn' hx hz hz' ht hu with ⟨sj,_,_,_,_,cj,j18,j21⟩
  rcases tableF n (i+1) z t (by linarith) hn (hx.trans hz) ht hu with ⟨_,_,_,_,_,cf,_⟩
  obtain ⟨ij,jf⟩ := bridgeComparison hx hz ht hu n i
  refine ⟨sj,compare ci cj ij,compare cj cf jf,?_,?_⟩
  all_goals dsimp only [piece,Bid,Ask]
  all_goals constructor <;> linarith only [hi,hn,hx,hz,ht,hu,j18,j21]

theorem piece_cap (hi : 0 ≤ i) (hn : i+1 ≤ n) (hx : 0 ≤ x) (hz : x ≤ 1) :
    Ask n (10240*n+192*(i+1)-1) ((rowI n i x 1).F 18) := by
  rcases tableI n i x 1 hi hn hx hz le_rfl with ⟨_,_,_,_,_,_,_,i18,_⟩
  unfold Ask
  constructor <;> linarith

theorem piece_open (hn : 1 ≤ n) (hz : 0 ≤ z) (hu : z ≤ 1) :
    State n (126720*n) (rowO n 0 0 z) ∧
    Calendar (rowO n 0 0 z) (rowF n 0 0 z) ∧
    Bid n (inlet n 0) ((rowO n 0 0 z).F 18) := by
  rcases tableO n 0 0 z le_rfl (by linarith) le_rfl hz hu with ⟨so,_,_,_,_,co,o18⟩
  rcases tableF n 0 0 z le_rfl (by linarith) le_rfl hz hu with ⟨_,_,_,_,_,cf,_⟩
  refine ⟨so,compare co cf ?_,?_⟩
  · intro k hk
    simp only [grid,List.mem_cons,List.not_mem_nil] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h <;> first | contradiction | exact le_rfl
  · unfold Bid inlet
    constructor <;> linarith

end
end Four
