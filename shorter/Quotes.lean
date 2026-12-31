import shorter.Schedule

/-!
# Price and strike checks on the listed options

In the scaled units, a price is a whole number of ticks when seven times
the price is an integer. Dividing by 6400 n gives tick 1/(44800 n).
-/

namespace Shorter
noncomputable section

def Quote.strike : Quote → ℕ
  | .bid k _ | .ask k _ => k

def Quote.side : Quote → ℝ
  | .bid _ p | .ask _ p => p

def Quote.lower (n : ℝ) : Quote → ℝ
  | .bid _ p => p
  | .ask _ p => p - 1600*n

def Quote.upper (n : ℝ) : Quote → ℝ
  | .bid _ p => p + 1600*n
  | .ask _ p => p

theorem Quote.interval (q : Quote) (n : ℝ) (p : Four.Row) :
    q.holds n p ↔ q.lower n ≤ p.F q.strike ∧ p.F q.strike ≤ q.upper n := by
  cases q <;> rfl

def Tick (r : ℝ) : Prop := ∃ z : ℤ, 7*r = z

theorem Tick.normalized {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (h : Tick r) :
    ∃ z : ℤ, r / (6400*(n:ℝ)) = z / (44800*(n:ℝ)) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  rw [← hz]
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp
  ring

def Spread (n l u : ℝ) : Prop :=
  0 < l ∧ u-l = 1600*n ∧ Tick l ∧ Tick u

theorem Spread.normalized {n : ℕ} (hn : 2 ≤ n) {l u : ℝ} (h : Spread n l u) :
    (u-l) / (6400*(n:ℝ)) = 1/4 := by
  rw [h.2.1]
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  field_simp
  ring

theorem initial_spread {n : ℕ} (hn : 2 ≤ n) : Spread n (125120*(n:ℝ)) (126720*n) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by linarith,by ring,⟨7*(125120*n), by push_cast; ring⟩,
    ⟨7*(126720*n), by push_cast; ring⟩⟩

private theorem spread_of_side {q : Quote} {n : ℕ} (hp : 0 < q.lower n)
    (ht : Tick q.side) : Spread n (q.lower n) (q.upper n) := by
  obtain ⟨z,hz⟩ := ht
  cases q with
  | bid k p =>
    change 7*p = z at hz
    refine ⟨hp,by simp [Quote.upper,Quote.lower],⟨z,hz⟩,⟨z+11200*n,?_⟩⟩
    simp only [Quote.upper]
    push_cast
    linarith only [hz]
  | ask k p =>
    change 7*p = z at hz
    refine ⟨hp,by simp [Quote.upper,Quote.lower],⟨z-11200*n,?_⟩,⟨z,hz⟩⟩
    simp only [Quote.lower]
    push_cast
    linarith only [hz]

private theorem ticks (n i : ℕ) (t : Phase) : ∀ q ∈ book n i t, Tick q.side := by
  cases t with
  | old t =>
    cases t <;> simp [book,Quote.side,Four.inlet,Four.outlet]
    · exact ⟨7*(24320*n),by push_cast; ring⟩
    · exact ⟨⟨7*(84480*(n:ℤ)-192*i),by push_cast; ring⟩,
        ⟨7*(35840*(n:ℤ)-192*i),by push_cast; ring⟩⟩
    · exact ⟨⟨7*(20480*n+576*i+192),by push_cast; ring⟩,
        ⟨7*(14080*n+384*(i+1)),by push_cast; ring⟩⟩
    · exact ⟨⟨7*(61440*(n:ℤ)-576*i-1536),by push_cast; ring⟩,
        ⟨7*(15360*(n:ℤ)-64*i-768),by push_cast; ring⟩,⟨7*(6400*n),by push_cast; ring⟩⟩
    · exact ⟨7*(16640*n+384*i),by push_cast; ring⟩
    · exact ⟨⟨7*(20480*n+64*(i+1)),by push_cast; ring⟩,
        ⟨7*(10240*n+192*(i+1)),by push_cast; ring⟩⟩
  | k =>
    simp [book,Quote.side,lastBid,lastAsk]
    exact ⟨⟨634304*n+576,by push_cast; ring⟩,
      ⟨7*(10432*(n:ℤ)-192),by push_cast; ring⟩⟩

private theorem positive {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) (t : Phase) :
    ∀ q ∈ book n i t, 0 < q.lower n := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast hn
  have b : (i:ℝ) < n := by exact_mod_cast hi
  have c : (0:ℝ) ≤ i := Nat.cast_nonneg _
  cases t with
  | k => simp [book,Quote.lower,lastBid,lastAsk]; constructor <;> linarith
  | old t =>
    cases t <;> simp [book,Quote.lower,Four.inlet,Four.outlet]
    all_goals repeat' apply And.intro
    all_goals linarith

theorem option_spreads {n : ℕ} (hn : 2 ≤ n) :
    ∀ d ∈ schedule n, ∀ q ∈ book n d.1 d.2, Spread n (q.lower n) (q.upper n) := by
  rintro ⟨i,t⟩ hd q hq
  have ht := (mem_schedule hn i t).mp hd
  have hi : i < n := by
    cases t with
    | k => simp only [present] at ht; omega
    | old p => cases p <;> simp only [present,Four.present] at ht <;> omega
  exact spread_of_side (positive hn hi t q hq) (ticks n i t q hq)

theorem by_date (n i : ℕ) (t : Phase) :
    (book n i t).length ≤ 3 ∧ ((book n i t).map Quote.strike).Nodup ∧
    ∀ k ∈ (book n i t).map Quote.strike, k ∈ Four.strikes := by
  cases t with
  | k => simp [book,Quote.strike,Four.strikes]
  | old p => cases p <;> simp [book,Quote.strike,Four.strikes]

theorem exact_strikes {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∃ d ∈ schedule n, k ∈ (book n d.1 d.2).map Quote.strike) ↔ k ∈ Four.strikes := by
  constructor
  · rintro ⟨d,_,h⟩
    exact (by_date n d.1 d.2).2.2 k h
  · have h : 0 < n-1 := by omega
    have hf := (mem_schedule hn 0 (.old .f)).mpr h
    have hh := (mem_schedule hn 0 (.old .h)).mpr h
    simp only [Four.strikes,List.mem_cons,List.not_mem_nil]
    rintro (rfl|rfl|rfl|rfl|he)
    · exact ⟨_,hf,by simp [book,Quote.strike]⟩
    · exact ⟨_,hf,by simp [book,Quote.strike]⟩
    · exact ⟨_,hh,by simp [book,Quote.strike]⟩
    · exact ⟨_,hh,by simp [book,Quote.strike]⟩
    · contradiction

/-- Undo the three-unit adjustment to recover the four listed strikes. -/
theorem actual_strikes {n : ℕ} (hn : 2 ≤ n) (s : ℕ) :
    (∃ d ∈ schedule n, s ∈ ((book n d.1 d.2).map Quote.strike).map (· + 3)) ↔
      s ∈ [9,17,21,24] := by
  have h : Four.strikes.map (· + 3) = [9,17,21,24] := rfl
  rw [← h,List.mem_map]
  constructor
  · rintro ⟨d,hd,hs⟩
    obtain ⟨k,hk,e⟩ := List.mem_map.mp hs
    exact ⟨k,(exact_strikes hn k).mp ⟨d,hd,hk⟩,e⟩
  · rintro ⟨k,hk,e⟩
    obtain ⟨d,hd,hq⟩ := (exact_strikes hn k).mpr hk
    exact ⟨d,hd,List.mem_map.mpr ⟨k,hq,e⟩⟩

end
end Shorter
