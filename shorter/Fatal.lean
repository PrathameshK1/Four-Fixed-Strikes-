import shorter.Market
import four.Fatal

/-!
# Failure for every admissible path after n rounds

Only the original block implications are reused. Their witnesses and the
longer market's terminal cap play no role in the impossibility proof.
-/
namespace Shorter
noncomputable section
open Four (Row Legal grid addPoint ray inlet outlet relay)
open Four.Extinction

variable {p : Row}

/-- The chord at 6 through 0 and 21 detects the entire lower anchor. -/
theorem terminal_chord (h : Legal p) :
    90*p.low ≤ 15*p.C 0 + 6*p.C 21 - 21*p.C 6 := by
  induction h with
  | empty => simp only [ray]; linarith
  | add y s u _ _ _ hu _ ih =>
    simp only [addPoint,Nat.sub_zero]
    split
    · next e =>
      subst y
      norm_num
      linarith only [ih]
    · have hn : 21*(y-6) ≤ 15*y + 6*(y-21) := by omega
      have hr : 21*((y-6:ℕ):ℝ) ≤ 15*(y:ℝ) + 6*((y-21:ℕ):ℝ) := by exact_mod_cast hn
      linarith only [ih,mul_le_mul_of_nonneg_left hr hu]

theorem first_interval (h : Legal p) : p.C 6 = p.C 0 - 6*p.mass + 6*p.zero := by
  induction h with
  | empty => simp only [ray]; ring
  | add y s u hy _ _ _ _ ih =>
    simp only [grid,List.mem_cons,List.not_mem_nil] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
    all_goals first | contradiction | (norm_num [addPoint]; linarith only [ih])

variable {n i : ℕ} {v : Path}

theorem opening_bound (h : Market n v) : inlet n 0 ≤ (v.blk 0).F.C 18 :=
  h.opening.2.1.trans ((adjusted_le h.opening.1.1 18).trans (h.start _ (by simp [grid])))

/-- The mean constraint is an interval. Equality at its upper end is forced. -/
theorem fixed_mean (hn : 2 ≤ n) (h : Market n v) : v.m = 126720*(n:ℝ) := by
  have hc := h.core 0 (by omega)
  have hin : inlet n (0:ℕ) ≤ (v.blk 0).F.C 18 := by simpa using opening_bound h
  have hr := (lock hc h.initial.2 hin).1
  have hsum : (v.blk 0).F.C 12 - 49920*n + 4*((v.blk 0).F.C 20 - outlet n (0:ℕ)) ≤ 0 := by
    linarith only [g_bound hc,chord_bound hc,hi_bound hc]
  unfold residual at hr
  unfold outlet at hsum
  unfold inlet at hin
  linarith only [hr,hsum,hin,hc.sf.2.2,hc.fb.1,hc.fa.2,h.initial.2]

def Reached (n i : ℕ) : Prop :=
  ∀ v, face n i v → inlet n i ≤ (v.blk i).F.C 18

theorem purge (hi : i < n-1) (hr : Reached n i) (h : face n (i+1) v) :
    (v.blk i).F.zero = 0 := by
  apply (h.2 i (.old .f) hi).1
  intro u hu
  have hm := underlying hu
  exact (lock (hm.core i hi) hm.initial.2 (hr u hu)).2

theorem reach (n i : ℕ) (hi : i < n-1) : Reached n i := by
  induction i with
  | zero =>
    intro v hv
    simpa using opening_bound (underlying hv)
  | succ i ih =>
    intro v hv
    have h := underlying hv
    have hi' : i < n-1 := by omega
    have hr := ih hi'
    simpa using pass (h.core i hi') (h.link i hi) h.initial.2
      (hr v hv.1) (purge hi' hr hv)

/-- The last surviving block forces the 21 call at K above its reference value. -/
theorem force_last (hn : 2 ≤ n) (hv : face n (n-1) v) :
    14080*(n:ℝ) + 384*((n:ℝ)-1) ≤ v.K.C 21 := by
  have h := underlying hv
  have hi : n-2 < n-1 := by omega
  have hs : face n (n-2+1) v := by rwa [show n-2+1 = n-1 by omega]
  have hr := reach n (n-2) hi
  have b := h.core _ hi
  have hk : 21 ∈ grid := by simp [grid]
  have t := (emit b h.initial.2 (hr v hs.1) (purge hi hr hs)).2
  have e := (t.trans (b.hi _ hk)).trans (h.finish _ hk)
  unfold relay at e
  rw [Nat.cast_sub hn] at e
  norm_num at e
  linarith only [e]

/-- The single vertical plus the chord closes the last face. The mass at
zero is evaluated for all survivors, without assuming a particular law. -/
theorem terminal_lock (hn : 2 ≤ n) (h : Market n v)
    (he : 14080*(n:ℝ) + 384*((n:ℝ)-1) ≤ v.K.C 21) :
    v.K.low = 0 ∧ v.K.zero = (21760*(n:ℝ) + 384*((n:ℝ)-1))/21 := by
  obtain ⟨hs,hb,ha⟩ := h.last
  have hm := hs.2.2.trans (fixed_mean hn h)
  have hc := terminal_chord hs.1
  have hl := low_nonneg hs.1
  have hv' : lastBid n - lastAsk n ≤ v.K.C 6 - v.K.C 21 :=
    (sub_le_sub hb.1 ha.2).trans (shadow_spread hs.1 (by decide))
  unfold lastBid lastAsk at hv'
  have ha' : v.K.C 6 = (661760*(n:ℝ) + 768*((n:ℝ)-1))/7 := by
    linarith only [hm,he,hc,hl,hv']
  constructor
  · linarith only [hm,he,hc,hl,hv',ha']
  · linarith only [first_interval hs.1,hs.2.1,hm,ha']

theorem last_lock (hn : 2 ≤ n) (hv : face n (n-1) v) :
    v.K.low = 0 ∧ v.K.zero = (21760*(n:ℝ) + 384*((n:ℝ)-1))/21 :=
  terminal_lock hn (underlying hv) (force_last hn hv)

theorem fatal (n : ℕ) (hn : 2 ≤ n) : ¬ ∃ v, face n n v := by
  rintro ⟨v,hv⟩
  have ht : face n (n-1+1) v := by rwa [show n-1+1 = n by omega]
  have hz : v.K.zero = 0 := (ht.2 (n-1) .k rfl).1 (fun u h => (last_lock hn h).1)
  have hr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [hz,(last_lock hn ht.1).2,hr]

end
end Shorter
