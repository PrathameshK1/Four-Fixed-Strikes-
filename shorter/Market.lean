import four.Market

/-!
# The four-strike market ending in a single vertical

For n ≥ 2 retain the opening, n−1 four-date blocks and n−2 bridges.
Append one final date K. In the units of Four.Market, mass is 6400 n,
the width is 1600 n and one tick is 1/7. The earlier terminal cap is absent.
All legal rows, including their possible nonnegative excess, are available.
-/

namespace Shorter
noncomputable section
open Four (Row State Calendar Bid Ask Core Link inlet outlet)

structure Path extends Four.Path where
  K : Row

inductive Phase where
  | old (t : Four.Phase)
  | k

def present (n i : ℕ) : Phase → Prop
  | .old t => Four.present (n-1) i t
  | .k => i = n-1

def date (v : Path) (i : ℕ) : Phase → Row
  | .old t => Four.date v.toPath i t
  | .k => v.K

def lastBid (n : ℝ) := (634880*n - 576*(n-1))/7
def lastAsk (n : ℝ) := 10240*n + 192*(n-1)

inductive Quote where
  | bid (strike : ℕ) (price : ℝ)
  | ask (strike : ℕ) (price : ℝ)

def Quote.holds (n : ℝ) (p : Row) : Quote → Prop
  | .bid k b => Bid n b (p.F k)
  | .ask k a => Ask n a (p.F k)

/-- The complete option list used by both the feasible set and the count. -/
def book (n i : ℝ) : Phase → List Quote
  | .old .opening => [.bid 18 (inlet n 0)]
  | .old .f => [.bid 6 (84480*n-192*i), .ask 14 (35840*n-192*i)]
  | .old .g => [.ask 14 (20480*n+576*i+192), .bid 18 (14080*n+384*(i+1))]
  | .old .h => [.ask 6 (61440*n-576*i-1536), .bid 18 (15360*n-64*i-768), .ask 21 (6400*n)]
  | .old .i => [.ask 14 (outlet n i)]
  | .old .j => [.bid 18 (20480*n+64*(i+1)), .ask 21 (10240*n+192*(i+1))]
  | .k => [.bid 6 (lastBid n), .ask 21 (lastAsk n)]

def Listed (n : ℕ) (v : Path) (i : ℕ) (t : Phase) : Prop :=
  State n v.m (date v i t) ∧ ∀ q ∈ book n i t, q.holds n (date v i t)

structure Market (n : ℕ) (v : Path) : Prop where
  initial : 125120*(n:ℝ) ≤ v.m ∧ v.m ≤ 126720*(n:ℝ)
  listing : ∀ i t, present n i t → Listed n v i t
  start : Calendar v.O (v.blk 0).F
  inside : ∀ i : ℕ, i < n-1 →
    Calendar (v.blk i).F (v.blk i).G ∧ Calendar (v.blk i).G (v.blk i).H ∧
    Calendar (v.blk i).H (v.blk i).I
  across : ∀ i : ℕ, i+1 < n-1 →
    Calendar (v.blk i).I (v.blk i).J ∧ Calendar (v.blk i).J (v.blk (i+1)).F
  finish : Calendar (v.blk (n-2)).I v.K

/-- At each step both tests use the entire previous face, at every date. -/
def face (n : ℕ) : ℕ → Path → Prop
  | 0, v => Market n v
  | j+1, v => face n j v ∧ ∀ (i : ℕ) (t : Phase), present n i t →
    ((∀ u, face n j u → (date u i t).low = 0) → (date v i t).zero = 0) ∧
    ((∀ u, face n j u → (date u i t).high = 0) → (date v i t).excess = 0)

variable {n j : ℕ} {v : Path}

theorem underlying (h : face n j v) : Market n v := by
  induction j with
  | zero => exact h
  | succ _ ih => exact ih h.1

theorem Market.opening (h : Market n v) :
    State n v.m v.O ∧ Bid n (inlet n 0) (v.O.F 18) := by
  simpa [Listed,date,Four.date,book,Quote.holds] using h.listing 0 (.old .opening) rfl

theorem Market.core (h : Market n v) (i : ℕ) (hi : i < n-1) : Core n i v.m (v.blk i) := by
  have hf := h.listing i (.old .f) hi
  have hg := h.listing i (.old .g) hi
  have hh := h.listing i (.old .h) hi
  have hi' := h.listing i (.old .i) hi
  simp [Listed,date,Four.date,book,Quote.holds] at hf hg hh hi'
  obtain ⟨fg,gh,hii⟩ := h.inside i hi
  exact ⟨hf.1,hg.1,hh.1,hi'.1,fg,gh,hii,hf.2.1,hf.2.2,hg.2.1,hg.2.2,
    hh.2.1,hh.2.2.1,hh.2.2.2,hi'.2⟩

theorem Market.link (h : Market n v) (i : ℕ) (hi : i+1 < n-1) :
    Link n i v.m (v.blk i) (v.blk (i+1)).F := by
  have hj := h.listing i (.old .j) hi
  simp [Listed,date,Four.date,book,Quote.holds] at hj
  exact ⟨hj.1,(h.across i hi).1,(h.across i hi).2,hj.2.1,hj.2.2⟩

theorem Market.last (h : Market n v) :
    State n v.m v.K ∧ Bid n (lastBid n) (v.K.F 6) ∧ Ask n (lastAsk n) (v.K.F 21) := by
  simpa [Listed,date,book,Quote.holds] using h.listing (n-1) .k rfl

/-- For existence alone one may restrict a witness of the longer market. -/
theorem Market.of_prefix (h : Four.Market n v.toPath) (hk : Listed n v (n-1) .k)
    (hc : Calendar (v.blk (n-2)).I v.K) : Market n v := by
  refine ⟨h.initial,?_,h.start,?_,?_,hc⟩
  · intro i t ht
    cases t with
    | k =>
      change i = n-1 at ht
      exact ht.symm ▸ hk
    | old t =>
      cases t <;> simp only [present,Four.present] at ht <;>
        simp [Listed,date,Four.date,book,Quote.holds]
      · exact ⟨h.so,h.first⟩
      · have b := h.core i (by omega)
        exact ⟨b.sf,b.fb,b.fa⟩
      · have b := h.core i (by omega)
        exact ⟨b.sg,b.ga,b.gb⟩
      · have b := h.core i (by omega)
        exact ⟨b.sh,b.ha,b.hb,b.ht⟩
      · have b := h.core i (by omega)
        exact ⟨b.si,b.ia⟩
      · have b := h.link i (by omega)
        exact ⟨b.sj,b.jb,b.ja⟩
  · intro i hi
    have b := h.core i (by omega)
    exact ⟨b.fg,b.gh,b.hi⟩
  · intro i hi
    have b := h.link i (by omega)
    exact ⟨b.ij,b.jf⟩

end
end Shorter
