import shorter.Table

/-!
# A single finite upper node in place of the recession ray

Compress an atom at shadow 27+h by subtracting h from both of its
coordinates. Record h times its mass in the excess field. For shadow
strikes through 27 and adjusted settlement strikes through 21 this is
an exact representation. The cap condition is necessary and sufficient.
-/
namespace Shorter.Capped
noncomputable section
open Four

def bump (b : ℝ) (p : Row) : Row :=
  {p with C := fun k => p.C k + b, F := fun k => p.F k + b, excess := p.excess + b}

structure Atom where
  y : ℝ
  s : ℝ
  u : ℝ

def Valid (h : ℝ) (a : Atom) : Prop :=
  ((∃ y ∈ grid, a.y = (y:ℝ)) ∨ a.y = 27 + h) ∧
  0 ≤ a.s ∧ a.s ≤ a.y ∧ a.y ≤ a.s + 6 ∧ 0 ≤ a.u

/-- Each generator inserts a genuine point mass in the enlarged strip.
There is no free excess moment, even at the initial stage. -/
inductive Writes (h : ℝ) : List Atom → Row → Prop where
  | nil : Writes h [] (ray 0)
  | old {xs : List Atom} {p : Row} (y : ℕ) (s u : ℝ) :
      y ∈ grid → 0 ≤ s → s ≤ y → (y:ℝ) ≤ s+6 → 0 ≤ u → Writes h xs p →
      Writes h (⟨y,s,u⟩ :: xs) (addMark y s u p)
  | top {xs : List Atom} {p : Row} (s u : ℝ) :
      21 ≤ s → s ≤ 27 → 0 ≤ u → Writes h xs p →
      Writes h (⟨27+h,s+h,u⟩ :: xs) (bump (h*u) (addMark 27 s u p))

def total (f : Atom → ℝ) : List Atom → ℝ
  | [] => 0
  | a::xs => a.u*f a + total f xs

variable {h : ℝ} {p : Row} {xs : List Atom}

theorem all_valid (hh : 0 < h) (w : Writes h xs p) : ∀ a ∈ xs, Valid h a := by
  induction w with
  | nil => simp
  | old y s u hy hs hsy hys hu _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨⟨Or.inl ⟨y,hy,rfl⟩,hs,hsy,hys,hu⟩,ih⟩
  | top s u hs hs' hu _ ih =>
    rw [List.forall_mem_cons]
    refine ⟨⟨Or.inr rfl,?_,?_,?_,hu⟩,ih⟩ <;> dsimp <;> linarith

theorem encodes (ok : ∀ a ∈ xs, Valid h a) : ∃ p, Writes h xs p := by
  induction xs with
  | nil => exact ⟨_,Writes.nil⟩
  | cons a xs ih =>
    obtain ⟨y,s,u⟩ := a
    obtain ⟨p,w⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    have z := ok _ List.mem_cons_self
    simp only [Valid] at z
    obtain ⟨(⟨x,hx,rfl⟩|rfl),hs,hsy,hys,hu⟩ := z
    · exact ⟨_,Writes.old x s u hx hs hsy hys hu w⟩
    · have a := Writes.top (s-h) u (by linarith) (by linarith) hu w
      rw [sub_add_cancel] at a
      exact ⟨_,a⟩

theorem shadow (hh : 0 < h) (w : Writes h xs p) {k : ℕ} (hk : k ≤ 27) :
    total (fun a => max (a.y-k) 0) xs = p.C k := by
  have hk' : (k:ℝ) ≤ 27 := by exact_mod_cast hk
  induction w with
  | nil => rfl
  | old y s u _ _ _ _ _ _ ih =>
    have e : max ((y:ℝ)-k) 0 = ((y-k:ℕ):ℝ) := by
      rcases le_total k y with l|l
      · rw [Nat.cast_sub l,max_eq_left (by exact sub_nonneg.mpr (by exact_mod_cast l))]
      · rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,max_eq_right (by exact sub_nonpos.mpr (by exact_mod_cast l))]
    simp only [total,ih,addMark,e]
  | top s u _ _ _ _ ih =>
    simp only [total,ih,bump,addMark,Nat.cast_sub hk,Nat.cast_ofNat,
      max_eq_left (by linarith : (0:ℝ) ≤ 27+h-k)]
    ring

theorem settlement (hh : 0 < h) (w : Writes h xs p) {k : ℕ} (hk : k ≤ 21) :
    total (fun a => max (a.s-k) 0) xs = p.F k := by
  have hk' : (k:ℝ) ≤ 21 := by exact_mod_cast hk
  induction w with
  | nil => rfl
  | old _ _ _ _ _ _ _ _ _ ih => simp only [total,ih,addMark]
  | top s u hs _ _ _ ih =>
    simp only [total,ih,bump,addMark,
      max_eq_left (by linarith : (0:ℝ) ≤ s+h-k),max_eq_left (by linarith : (0:ℝ) ≤ s-k)]
    ring

theorem endpoint (hh : 0 < h) (w : Writes h xs p) :
    total (fun a => max (a.y-(27+h)) 0) xs = 0 := by
  induction w with
  | nil => rfl
  | old y s u hy _ _ _ _ _ ih =>
    have e : (y:ℝ) ≤ 27 := by
      exact_mod_cast (show y ≤ 27 by simp [grid] at hy; omega)
    simp [total,ih,max_eq_right (by linarith : (y:ℝ)-(27+h) ≤ 0)]
  | top s u _ _ _ _ ih => simp [total,ih]

theorem indicators (hh : 0 < h) (w : Writes h xs p) :
    total (fun _ => 1) xs = p.mass ∧
    total (fun a => if a.y = 0 then 1 else 0) xs = p.zero ∧
    total (fun a => if a.y = 6 then 1 else 0) xs = p.low ∧
    h*total (fun a => if a.y = 27+h then 1 else 0) xs = p.excess := by
  induction w with
  | nil => simp [total,ray]
  | old y s u hy _ _ _ _ _ ih =>
    have he : (y:ℝ) ≤ 27 := by
      exact_mod_cast (show y ≤ 27 by simp [grid] at hy; omega)
    have hn : (y:ℝ) ≠ 27+h := by linarith
    have hs : (y:ℝ) = 6 ↔ y = 6 := by norm_cast
    simp [total,addMark,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,hn,hs,mul_ite]
  | top s u _ _ _ _ ih =>
    have ha : (27:ℝ)+h ≠ 0 := by linarith
    have hb : (27:ℝ)+h ≠ 6 := by linarith
    simp [total,addMark,bump,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,ha,hb,mul_add]
    ring

theorem add_ray {b : ℝ} (hb : 0 ≤ b) (hp : RealLegal p) : RealLegal (bump b p) := by
  induction hp with
  | empty r hr =>
    have e : bump b (ray r) = ray (r+b) := by rfl
    exact e.symm ▸ RealLegal.empty _ (add_nonneg hr hb)
  | add y s u hy hs hsy hys hu _ ih =>
    have e : ∀ p, bump b (addMark y s u p) = addMark y s u (bump b p) := by
      intro p
      simp only [bump,addMark,add_assoc]
    rw [e]
    exact RealLegal.add _ _ _ hy hs hsy hys hu ih

theorem necessary (hh : 0 < h) (w : Writes h xs p) :
    RealLegal p ∧ p.excess ≤ h*p.high := by
  induction w with
  | nil => exact ⟨.empty 0 le_rfl,by simp [ray]⟩
  | old y s u hy hs hsy hys hu _ ih =>
    refine ⟨.add _ _ _ hy hs hsy hys hu ih.1,ih.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ hh.le
    simp only [addMark]
    split <;> linarith
  | top s u hs hs' hu _ ih =>
    refine ⟨add_ray (mul_nonneg hh.le hu) (.add _ _ _ (by simp [grid])
       (by linarith) (by norm_num; linarith) (by norm_num; linarith) hu ih.1),?_⟩
    simp [bump,addMark,mul_add]
    linarith only [ih.2]

theorem high_nonneg (hp : RealLegal p) : 0 ≤ p.high := by
  induction hp with
  | empty => exact le_rfl
  | add y s u _ _ _ _ hu _ ih =>
    simp only [addMark]
    split <;> linarith

theorem allocate (hh : 0 < h) (hp : RealLegal p) (z : ℝ) (hz : 0 ≤ z)
    (hu : z ≤ h*p.high) : ∃ xs, Writes h xs (bump (z-p.excess) p) := by
  induction hp generalizing z with
  | empty r hr =>
    simp [ray] at hu
    have e : z = 0 := le_antisymm hu hz
    subst z
    simp only [bump,ray,zero_sub,add_neg_cancel]
    exact ⟨_,.nil⟩
  | @add p y s u hy hs hsy hys hw hp ih =>
    by_cases ey : y = 27
    · subst y
      have he := mul_nonneg hh.le (high_nonneg hp)
      let t := min z (h*p.high)
      have ht : 0 ≤ t := le_min hz he
      obtain ⟨xs,w⟩ := ih t ht (min_le_right _ _)
      let a := (z-t)/h
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (min_le_left _ _)) hh.le
      have eq : a*h = z-t := div_mul_cancel₀ _ hh.ne'
      have hu' : a ≤ u := by
        simp [addMark,mul_add] at hu
        apply (div_le_iff₀ hh).mpr
        unfold t
        rcases le_total z (h*p.high) with l|l
        · rw [min_eq_left l, sub_self]
          exact mul_nonneg hw hh.le
        · rw [min_eq_right l]
          linarith
      have wr := Writes.top s a (by norm_num at hys; linarith) (by simpa using hsy) ha
        (Writes.old 27 s (u-a) hy hs hsy hys (sub_nonneg.mpr hu') w)
      have e : bump (h*a) (addMark 27 s a (addMark 27 s (u-a) (bump (t-p.excess) p))) =
          bump (z-(addMark 27 s u p).excess) (addMark 27 s u p) := by
        simp only [bump,addMark,Row.mk.injEq]
        norm_num
        refine ⟨by ring,?_,?_,by ring,by linarith⟩
        all_goals funext k; linarith only [eq]
      rw [e] at wr
      exact ⟨_,wr⟩
    · simp only [addMark,if_neg ey,zero_add] at hu
      obtain ⟨xs,w⟩ := ih z hz hu
      have e : bump (z-(addMark y s u p).excess) (addMark y s u p) =
          addMark y s u (bump (z-p.excess) p) := by simp only [bump,addMark,add_assoc]
      rw [e]
      exact ⟨_,.old y s u hy hs hsy hys hw w⟩

theorem realizable (hh : 0 < h) :
    (∃ xs, Writes h xs p) ↔ RealLegal p ∧ p.excess ≤ h*p.high := by
  constructor
  · rintro ⟨xs,w⟩
    exact necessary hh w
  · rintro ⟨hp,he⟩
    simpa [bump] using allocate hh hp p.excess (by
      clear he
      induction hp with
      | empty r hr => exact hr
      | add _ _ _ _ _ _ _ _ _ ih => exact ih) he

#print axioms realizable
end
end Shorter.Capped
