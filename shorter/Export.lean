import shorter.Table

/-! Integer quote generation. Strike numbers here are the actual, unadjusted
strikes. The rows are converted to the units of the proof by dividing both
sides by seven and subtracting three from each strike. The normalised price
represented by z ticks is z / (44800 n). -/
namespace Shorter
namespace Export

abbrev Line := ℕ × ℤ × ℤ

def initial (n : ℕ) : ℤ × ℤ := (875840*(n:ℤ),887040*(n:ℤ))
def base (n : ℕ) : ℕ := 44800*n

def buy (n : ℤ) (K : ℕ) (b : ℤ) : Line := (K,b,b+11200*n)
def sell (n : ℤ) (K : ℕ) (a : ℤ) : Line := (K,a-11200*n,a)

/-- The first premium in each line is always the bid, regardless of
which side pins the quoted interval in the construction. -/
def tickbook (n i : ℤ) : Phase → List Line
  | .old .opening => [buy n 21 (7*24320*n)]
  | .old .f => [buy n 9 (7*(84480*n-192*i)), sell n 17 (7*(35840*n-192*i))]
  | .old .g => [sell n 17 (7*(20480*n+576*i+192)), buy n 21 (7*(14080*n+384*(i+1)))]
  | .old .h => [sell n 9 (7*(61440*n-576*i-1536)), buy n 21 (7*(15360*n-64*i-768)),
                sell n 24 (7*6400*n)]
  | .old .i => [sell n 17 (7*(16640*n+384*i))]
  | .old .j => [buy n 21 (7*(20480*n+64*(i+1))),sell n 24 (7*(10240*n+192*(i+1)))]
  | .k => [buy n 9 (634880*n-576*(n-1)),sell n 24 (7*(10240*n+192*(n-1)))]

noncomputable def decode (x : Line) : ℕ × ℝ × ℝ :=
  (x.1-3,(x.2.1:ℝ)/7,(x.2.2:ℝ)/7)

theorem initial_spec (n : ℕ) :
    (initial n).1 / (7:ℝ) = 125120*(n:ℝ) ∧
    (initial n).2 / (7:ℝ) = 126720*(n:ℝ) := by
  simp only [initial]
  push_cast
  constructor <;> ring

theorem tickbook_spec (n i : ℕ) (t : Phase) :
    (tickbook n i t).map decode =
      (book n i t).map fun q => (q.strike,q.lower n,q.upper n) := by
  cases t with
  | old t =>
    cases t <;> simp [tickbook,decode,book,buy,sell,Quote.lower,Quote.upper,
      Quote.strike,Four.inlet,Four.outlet] <;> ring_nf <;> simp
  | k =>
    simp [tickbook,decode,book,buy,sell,Quote.lower,Quote.upper,Quote.strike,
      lastBid,lastAsk]
    ring_nf
    simp

def fits (n : ℕ) (s : Sheet) : Prop :=
  ((initial n).1 / (7:ℝ) ≤ s.m ∧ s.m ≤ (initial n).2 / (7:ℝ)) ∧
  (∀ d ∈ schedule n, FullState n s.m (s.row d) ∧
    ∀ x ∈ (tickbook n d.1 d.2).map decode,
      x.2.1 ≤ (s.row d).F x.1 ∧ (s.row d).F x.1 ≤ x.2.2) ∧
  ∀ a ∈ schedule n, ∀ b ∈ schedule n, serial a < serial b →
    Four.Calendar (s.row a) (s.row b)

theorem fits_iff (n : ℕ) (s : Sheet) : fits n s ↔ FitsTable n s := by
  simp only [fits,FitsTable,(initial_spec n).1,(initial_spec n).2,tickbook_spec,List.forall_mem_map]

def round (n : ℕ) : ℕ → Sheet → Prop
  | 0, s => fits n s
  | j+1, s => round n j s ∧ ∀ d ∈ schedule n,
    ((∀ a, round n j a → (a.row d).low = 0) → (s.row d).zero = 0) ∧
    ((∀ a, round n j a → (a.row d).high = 0) → (s.row d).excess = 0)

theorem round_iff (n j : ℕ) (s : Sheet) : round n j s ↔ tableFace n j s := by
  induction j generalizing s with
  | zero => exact fits_iff n s
  | succ _ ih => simp only [round,tableFace,ih]

theorem first_empty (n : ℕ) (hn : 2 ≤ n) (j : ℕ) :
    (¬ ∃ s, round n j s) ↔ n ≤ j := by
  simp only [round_iff]
  exact (table_depth n hn).2.2 j

#print axioms tickbook_spec
#print axioms first_empty
end Export
end Shorter
