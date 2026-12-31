import four.Market

/-!
# Four adjusted strikes force extinction on face n

This proof uses five calendar coordinates (12, 18, 20, 21, 27). The needed
inequalities are linear on Legal rows, so it suffices to check each
admissible atom and the recession ray. In each block a lower bound
on the 18 call exposes the missing anchor at the F date. A simultaneous
face reduction then forces zero mass to vanish, passing the bound to
the next block or contradicting the terminal quote.
-/
namespace Four
namespace Extinction

variable {p : Row}

theorem low_nonneg (h : Legal p) : 0 ≤ p.low := by
  induction h with
  | empty => exact le_rfl
  | add y s u _ _ _ hu _ ih =>
    simp only [addPoint]
    split <;> linarith

theorem adjusted_le (h : Legal p) (k : ℕ) : p.F k ≤ p.C k := by
  induction h with
  | empty => exact le_rfl
  | add y s u _ hsy _ hu _ ih =>
    have hr : ((s-k:ℕ):ℝ) ≤ ((y-k:ℕ):ℝ) := by exact_mod_cast (show s-k ≤ y-k by omega)
    exact add_le_add (mul_le_mul_of_nonneg_left hr hu) ih

theorem strip_le (h : Legal p) (k : ℕ) : p.C (k+6) ≤ p.F k := by
  induction h with
  | empty => exact le_rfl
  | add y s u _ _ hys hu _ ih =>
    have hn : y-(k+6) ≤ s-k := by omega
    have hr : ((y-(k+6):ℕ):ℝ) ≤ ((s-k:ℕ):ℝ) := by exact_mod_cast hn
    exact add_le_add (mul_le_mul_of_nonneg_left hr hu) ih

theorem strip_spread (h : Legal p) {j k : ℕ} (hjk : j ≤ k) :
    p.C (j+6) - p.C (k+6) ≤ p.F j - p.F k := by
  induction h with
  | empty => exact le_refl _
  | add y s u _ _ hys hu _ ih =>
    have hn : (y-(j+6))+(s-k) ≤ (s-j)+(y-(k+6)) := by omega
    have hr : ((y-(j+6):ℕ):ℝ)+((s-k:ℕ):ℝ) ≤ ((s-j:ℕ):ℝ)+((y-(k+6):ℕ):ℝ) := by
      exact_mod_cast hn
    simp only [addPoint]
    linarith only [ih, mul_le_mul_of_nonneg_left hr hu]

theorem shadow_spread (h : Legal p) {j k : ℕ} (hjk : j ≤ k) :
    p.F j - p.F k ≤ p.C j - p.C k := by
  induction h with
  | empty => exact le_refl _
  | add y s u _ hsy _ hu _ ih =>
    have hn : (s-j)+(y-k) ≤ (y-j)+(s-k) := by omega
    have hr : ((s-j:ℕ):ℝ)+((y-k:ℕ):ℝ) ≤ ((y-j:ℕ):ℝ)+((s-k:ℕ):ℝ) := by
      exact_mod_cast hn
    simp only [addPoint]
    linarith only [ih, mul_le_mul_of_nonneg_left hr hu]


def residual (p : Row) : ℝ :=
  p.C 0 + p.C 12 + 4*p.C 20 - 6*p.C 18 - 2*p.F 6 + 2*p.F 14

theorem low_bound (h : Legal p) : 6*p.low ≤ residual p := by
  induction h with
  | empty r hr => simp only [residual,ray]; linarith
  | add y s u _ hsy _ hu _ ih =>
    have hn : 6*(y-18)+2*(s-6) ≤ y+(y-12)+4*(y-20)+2*(s-14) := by omega
    have hr : 6*((y-18:ℕ):ℝ)+2*((s-6:ℕ):ℝ) ≤
        (y:ℝ)+((y-12:ℕ):ℝ)+4*((y-20:ℕ):ℝ)+2*((s-14:ℕ):ℝ) := by
      exact_mod_cast hn
    simp only [residual,addPoint,Nat.sub_zero] at ih ⊢
    split
    · next hy =>
      have hs : s-6 = 0 := by omega
      have ht : s-14 = 0 := by omega
      rw [hy,hs,ht]
      norm_num
      linarith
    · linarith only [ih,mul_le_mul_of_nonneg_left hr hu]

-- The only nodes below 12 are zero and the lower anchor 6.
theorem lower_identity (h : Legal p) :
    p.C 12 = p.C 0 - 12*p.mass + 12*p.zero + 6*p.low := by
  induction h with
  | empty r hr => simp only [ray]; ring
  | add y s u hy _ _ _ _ ih =>
    simp only [grid,List.mem_cons,List.not_mem_nil] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
    all_goals first | contradiction | (norm_num [addPoint]; linarith only [ih])

theorem chord (h : Legal p) : 2*p.C 24 ≤ p.C 21 + p.C 27 := by
  induction h with
  | empty => simp only [ray]; linarith
  | add y s u _ _ _ hu _ ih =>
    have hn : 2*(y-24) ≤ (y-21)+(y-27) := by omega
    have hr : 2*((y-24:ℕ):ℝ) ≤ ((y-21:ℕ):ℝ)+((y-27:ℕ):ℝ) := by exact_mod_cast hn
    simp only [addPoint]
    linarith only [ih,mul_le_mul_of_nonneg_left hr hu]

theorem triple (h : Legal p) :
    p.C 12 - 3*p.C 20 + 2*p.C 21 ≤ p.F 6 - 3*p.F 18 + 2*p.F 21 := by
  induction h with
  | empty => exact le_refl _
  | add y s u _ hsy hys hu _ ih =>
    have hn : (y-12)+2*(y-21)+3*(s-18) ≤ (s-6)+2*(s-21)+3*(y-20) := by omega
    have hr : ((y-12:ℕ):ℝ)+2*((y-21:ℕ):ℝ)+3*((s-18:ℕ):ℝ) ≤
        ((s-6:ℕ):ℝ)+2*((s-21:ℕ):ℝ)+3*((y-20:ℕ):ℝ) := by
      exact_mod_cast hn
    simp only [addPoint]
    linarith only [ih,mul_le_mul_of_nonneg_left hr hu]

private theorem k12 : 12 ∈ grid := by simp [grid]
private theorem k18 : 18 ∈ grid := by simp [grid]
private theorem k20 : 20 ∈ grid := by simp [grid]
private theorem k21 : 21 ∈ grid := by simp [grid]
private theorem k24 : 24 ∈ grid := by simp [grid]
private theorem k27 : 27 ∈ grid := by simp [grid]

variable {n i m : ℝ} {w : Block}

/-- Require the inlet quote, then add up slack across F, G, H and I. -/
theorem f_bound (h : Core n i m w) (hm : m ≤ 126720*n)
    (hi : inlet n i ≤ w.F.C 18) :
    residual w.F ≤ w.F.C 12 - 49920*n + 4*(w.F.C 20 - outlet n i) := by
  unfold residual outlet
  unfold inlet at hi
  linarith only [hm,hi,h.sf.2.2,h.fb.1,h.fa.2]

theorem g_bound (h : Core n i m w) :
    w.F.C 20 - outlet n i ≤ w.G.C 24 - (10240*n+192*(i+1)) := by
  have hs : w.G.C 20 - w.G.C 24 ≤ w.G.F 14 - w.G.F 18 :=
    strip_spread h.sg.1 (show 14 ≤ 18 by decide)
  unfold outlet
  linarith only [hs,h.ga.2,h.gb.1,h.fg _ k20]

theorem chord_bound (h : Core n i m w) :
    2*(w.G.C 24 - (10240*n+192*(i+1))) ≤ w.H.C 21 - relay n i := by
  have hr : w.H.C 27 ≤ w.H.F 21 := strip_le h.sh.1 21
  unfold relay
  linarith only [chord h.sg.1,h.gh _ k21,h.gh _ k27,hr,h.ht.2]

theorem hi_bound (h : Core n i m w) :
    w.F.C 12 - 49920*n + 2*(w.H.C 21 - relay n i) ≤ 0 := by
  have hs : w.I.C 20 ≤ w.I.F 14 := strip_le h.si.1 14
  have ha := h.ia.2
  unfold outlet at ha
  unfold relay
  linarith only [triple h.sh.1,h.ha.2,h.hb.1,h.ht.2,h.fg _ k12,h.gh _ k12,
    h.hi _ k20,hs,ha]

theorem lock (h : Core n i m w) (hm : m ≤ 126720*n)
    (hi : inlet n i ≤ w.F.C 18) : residual w.F = 0 ∧ w.F.low = 0 := by
  have hu : residual w.F ≤ 0 := by
    linarith only [f_bound h hm hi,g_bound h,chord_bound h,hi_bound h]
  have hl := low_nonneg h.sf.1
  have hb := low_bound h.sf.1
  constructor <;> linarith only [hu,hl,hb]

theorem emit (h : Core n i m w) (hm : m ≤ 126720*n)
    (hi : inlet n i ≤ w.F.C 18) (hz : w.F.zero = 0) :
    10240*n+192*(i+1) ≤ w.G.C 24 ∧ relay n i ≤ w.H.C 21 := by
  obtain ⟨hr,hl⟩ := lock h hm hi
  have hc : w.F.C 12 ≤ 49920*n := by
    linarith only [hm,hl,hz,lower_identity h.sf.1,h.sf.2.1,h.sf.2.2]
  have hw : 10240*n+192*(i+1) ≤ w.G.C 24 := by
    linarith only [hr,hc,f_bound h hm hi,g_bound h]
  exact ⟨hw,by linarith only [hw,chord_bound h]⟩

theorem pass {next : Row} (h : Core n i m w) (hl : Link n i m w next)
    (hm : m ≤ 126720*n) (hi : inlet n i ≤ w.F.C 18) (hz : w.F.zero = 0) :
    inlet n (i+1) ≤ next.C 18 := by
  have hj := shadow_spread hl.sj.1 (show 18 ≤ 21 by decide)
  have hr := (emit h hm hi hz).2
  unfold relay at hr
  unfold inlet
  linarith only [hj,hr,h.hi _ k21,hl.ij _ k21,hl.jf _ k18,hl.jb.1,hl.ja.2]

theorem dead (h : Core n i m w) (hm : m ≤ 126720*n)
    (hi : inlet n i ≤ w.F.C 18) (hz : w.F.zero = 0)
    (hc : Ask n (10240*n + 192*(i+1) - 1) (w.I.F 18)) : False := by
  have hs : w.I.C 24 ≤ w.I.F 18 := strip_le h.si.1 18
  linarith only [(emit h hm hi hz).1,h.gh _ k24,h.hi _ k24,hs,hc.2]

-- Faces are nested. A bound valid in every point on face i forces the
-- low mass at date Fᵢ to vanish there, hence the zero mass vanishes
-- throughout face i+1, even when other dates are deleted simultaneously.
theorem underlying {n j : ℕ} {v : Path} (h : face n j v) : Market n v := by
  have h0 := earlier (Nat.zero_le j) h
  rwa [face] at h0

def Reached (n i : ℕ) : Prop :=
  ∀ v, face n i v → inlet n i ≤ (v.blk i).F.C 18

theorem purge {n i : ℕ} (hi : i < n) (hr : Reached n i)
    {v : Path} (h : face n (i+1) v) : (v.blk i).F.zero = 0 := by
  rw [face] at h
  apply (h.2 i .f hi).1
  intro u hu
  have hm := underlying hu
  exact (lock (hm.core i hi) hm.initial.2 (hr u hu)).2

theorem reach (n i : ℕ) (hi : i < n) : Reached n i := by
  induction i with
  | zero =>
    intro v h
    have h0 := underlying h
    simpa using h0.first.1.trans ((adjusted_le h0.so.1 18).trans (h0.start _ k18))
  | succ i ih =>
    intro v h
    have hm := underlying h
    have hi' : i < n := by omega
    have hr := ih hi'
    have hp := pass (hm.core i hi') (hm.link i hi) hm.initial.2
      (hr v (earlier (Nat.le_succ i) h)) (purge hi' hr h)
    simpa using hp

end Extinction

open Extinction

/-- Any positive number n of blocks rules out every point on face n. -/
theorem fatal (n : ℕ) (hn : 0 < n) : ¬ ∃ v, face n n v := by
  rintro ⟨v,hv⟩
  have hm := underlying hv
  let i := n-1
  have hi : i < n := by unfold i; omega
  have he : i+1 = n := by unfold i; omega
  have hh : face n (i+1) v := by rwa [he]
  have hr := reach n i hi
  exact dead (hm.core i hi) hm.initial.2 (hr v (earlier hi.le hv))
    (purge hi hr hh) (hm.cap i he)

#print axioms fatal

end Four
