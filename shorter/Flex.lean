import shorter.Shave

/-! Vary the perturbation at index zero, carrying it forward to
the next index. Reduce the upper tail requirement at O and F₁. -/
namespace Shorter.Capped
noncomputable section
open Four (Row rowF rowO rowG rowH rowI rowJ piece addPoint ray)

def z (a : ℝ) (j i : ℕ) : ℝ := if i < j then 0 else if i = 0 then a else 1
def x (a : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => z a j i

variable {a : ℝ} {n j : ℕ}

lemma limits (ha : 0 < a) (hu : a ≤ 1) (j i : ℕ) :
    0 ≤ x a j i ∧ x a j i ≤ z a j i ∧ z a j i ≤ 1 ∧
    z a j i ≤ z a j (i+1) ∧ z a j (i+1) ≤ 1 := by
  cases i <;> simp only [x,z] <;> split_ifs <;> try omega
  all_goals try contradiction
  all_goals repeat' apply And.intro
  all_goals linarith

def raw (n j : ℕ) (a : ℝ) : Four.Path :=
  ⟨126720*n,rowO n 0 0 (z a j 0),fun i => piece n i (x a j i) (z a j i) (z a j (i+1))⟩

def trim (b : ℝ) (v : Four.Path) : Four.Path :=
  ⟨v.m,shave b v.O,fun i =>
   {v.blk i with F := if i = 0 then shave b (v.blk i).F else (v.blk i).F}⟩

lemma shave_value (a : ℝ) (p : Row) {k : ℕ} (hk : k ≤ 21) :
    (shave a p).F k = p.F k := by simp [shave,shift_zero a hk]

theorem trim_valid {v : Four.Path} {b : ℝ} (hb : 0 ≤ b) (h : Four.Market n v)
    (ho : Four.Legal (shave b v.O)) (hf : Four.Legal (shave b (v.blk 0).F)) :
    Four.Market n (trim b v) := by
  refine ⟨h.initial,shave_state h.so ho,ordered h.start b,?_,?_,?_,h.cap⟩
  · change Four.Bid _ _ ((shave b v.O).F 18)
    rw [shave_value _ _ (by decide)]
    exact h.first
  · intro i hi
    have c := h.core i hi
    by_cases e : i = 0
    · subst i
      refine ⟨shave_state c.sf hf,c.sg,c.sh,c.si,lowered c.fg hb,c.gh,c.hi,?_,?_,
           c.ga,c.gb,c.ha,c.hb,c.ht,c.ia⟩
      · simpa only [trim,if_pos rfl,if_true,shave_value _ _ (show 6 ≤ 21 by decide)] using c.fb
      · simpa only [trim,if_pos rfl,if_true,shave_value _ _ (show 14 ≤ 21 by decide)] using c.fa
    · simpa [trim,e] using c
  · intro i hi
    have q := h.link i hi
    refine ⟨q.sj,q.ij,?_,q.jb,q.ja⟩
    simpa [trim] using q.jf

theorem raw_valid (hn : 2 ≤ n) (hj : j < n) (ha : 0 < a) (hu : a ≤ 1) :
    Four.Market n (raw n j a) := by
  have hr : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨b,c,d,_,_⟩ := limits ha hu j 0
  have hh := Four.piece_open hr (b.trans c) d
  refine ⟨?_,hh.1,?_,hh.2.2,?_,?_,?_⟩
  · change 125120*(n:ℝ) ≤ 126720*n ∧ 126720*(n:ℝ) ≤ 126720*n
    constructor <;> linarith
  · simpa only [raw,piece,Nat.cast_zero,x] using hh.2.1
  · intro i hi
    obtain ⟨b,c,d,_,_⟩ := limits ha hu j i
    have hn' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    exact Four.piece_core (Nat.cast_nonneg i) hn' b c d _
  · intro i hi
    obtain ⟨b,c,_,d,e⟩ := limits ha hu j i
    have hn' : (i:ℝ)+1+1 ≤ n := by exact_mod_cast hi
    simpa only [raw,piece,Nat.cast_add,Nat.cast_one,x] using
      (Four.piece_link (Nat.cast_nonneg i) hn' b c d e)
  · intro i hi
    obtain ⟨b,c,d,_,_⟩ := limits ha hu j i
    have hlast : z a j i = 1 := by simp [z,show ¬i < j by omega,show i ≠ 0 by omega]
    have hn' : (i:ℝ)+1 ≤ n := by exact_mod_cast (le_of_eq hi)
    simpa only [raw,piece,hlast] using
      (Four.piece_cap (Nat.cast_nonneg i) hn' b (c.trans d))

def candidate (n j : ℕ) (a : ℝ) : Path :=
  ⟨trim (640*n) (raw n j a), terminal n (x a j (n-1))⟩

theorem market (hn : 2 ≤ n) (hj : j < n) (ha : 0 < a) (hu : a ≤ 1) :
    Market n (candidate n j a) := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have e : x a j (n-1) = z a j (n-2) := by rw [show n-1=n-2+1 by omega,x]
  obtain ⟨hx,hz,hup,_,_⟩ := limits ha hu j (n-2)
  obtain ⟨b,c,d,_,_⟩ := limits ha hu j 0
  obtain ⟨so,sf⟩ := initial_law h (b.trans c) d
  apply Market.of_prefix
  · exact trim_valid (by positivity) (raw_valid hn hj ha hu) so
       (by simpa only [raw,piece,Nat.cast_zero,x] using sf)
  · simp [Listed,date,candidate,raw,trim,book,Quote.holds,e]
    exact ⟨terminal_state h (hx.trans hz) hup,terminal_prices h _⟩
  · simpa only [candidate,trim,raw,piece,e,Nat.cast_sub hn,Nat.cast_ofNat] using
      (incoming h hx hz hup)

end
end Shorter.Capped
