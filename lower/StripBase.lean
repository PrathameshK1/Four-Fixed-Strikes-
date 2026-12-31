import lower.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Common tools for closing strip support comparisons under maxima
The proof uses only the two linear functionals known to pass the tests,
their candidate maximum, and scalar properties of the five marks.
-/
namespace Lower.Strip
noncomputable section

structure Setup (A B C D : ℝ) where
  ha : 0 ≤ A
  hb : A < B
  hc : B < C
  hd : 0 < D
  q : Quotes
  L : Form
  M : Form
  N : Form
  linL : Linear A B C D L
  linM : Linear A B C D M
  linN : Linear A B C D N
  dom : ∀ k : ℝ, max (L (c k) 1) (M (c k) 1) ≤ N (c k) 1
  exactK : ∀ k, Grid A B C D k → N (c k) 1 = max (L (c k) 1) (M (c k) 1)
  passL : Tests A B C D q L
  passM : Tests A B C D q M

variable {A B C D y s a b d K J : ℝ}

def Pass (P : Setup A B C D) (a b d : ℝ) : Prop :=
  rhs P.q a b d ≤ P.N (ψ A B C D a b d) (a+b+d)

theorem nonneg (K y : ℝ) : 0 ≤ c K y := le_max_right _ _
theorem c_hi (hy : K ≤ y) : c K y = y-K := max_eq_left (sub_nonneg.mpr hy)
theorem c_lo (hy : y ≤ K) : c K y = 0 := max_eq_right (sub_nonpos.mpr hy)

theorem c_mono (K : ℝ) (h : s ≤ y) : c K s ≤ c K y :=
  max_le_max (sub_le_sub_right h _) le_rfl

theorem c_rev (y : ℝ) (h : J ≤ K) : c K y ≤ c J y :=
  max_le_max (sub_le_sub_left h _) le_rfl

theorem c_shift (hk : 0 ≤ K) (y D : ℝ) : c K (c D y) = c (K+D) y := by
  rcases le_total y D with h|h
  · rw [c_lo h,c_lo hk,c_lo (by linarith : y ≤ K+D)]
  · rw [c_hi h]
    unfold c
    rw [show y-D-K = y-(K+D) by ring]

theorem c_vertical (hk : J ≤ K) (hsy : s ≤ y) :
    c J s-c K s ≤ c J y-c K y := by
  rcases le_total K s with h|h
  · rw [c_hi (hk.trans h),c_hi h,c_hi (hk.trans (h.trans hsy)),c_hi (h.trans hsy)]
    linarith
  · rcases le_total y K with u|u
    · rw [c_lo h,c_lo u]; linarith [c_mono J hsy]
    · rw [c_lo h,c_hi u,c_hi (hk.trans u)]
      linarith [c_mono J h,c_hi hk]

theorem c_step (hsy : s ≤ y) : c K y-c K s ≤ y-s := by
  rcases le_total K y with h|h
  · rw [c_hi h]
    have hh : s-K ≤ c K s := le_max_left _ _
    linarith
  · rw [c_lo h,c_lo (hsy.trans h)]; linarith

theorem gy (P : Setup A B C D) (hy : Grid A B C D y) : 0 ≤ y := by
  rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    linarith [P.ha,P.hb,P.hc,P.hd]

theorem c_le (hd : 0 ≤ D) (hy : 0 ≤ y) : c D y ≤ y :=
  max_le (sub_le_self _ hd) hy

def Mark (A B C D y s : ℝ) : Prop :=
  s = c D y ∨ s = y ∨ s = clip D y A ∨ s = clip D y B ∨ s = clip D y C

theorem clip_inside (hy : c D y ≤ y) (K : ℝ) :
    c D y ≤ clip D y K ∧ clip D y K ≤ y :=
  ⟨le_min hy (le_max_left _ _), min_le_left _ _⟩

theorem inside (hy : c D y ≤ y) (hm : Mark A B C D y s) : c D y ≤ s ∧ s ≤ y := by
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact ⟨le_rfl,hy⟩
  · exact ⟨hy,le_rfl⟩
  · exact clip_inside hy _
  · exact clip_inside hy _
  · exact clip_inside hy _

theorem at_mark (hm : Mark A B C D y s) (a b d : ℝ) :
    h A B C a b d s ≤ ψ A B C D a b d y := by
  simp only [ψ,le_max_iff]
  rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp

theorem attain (A B C D a b d y : ℝ) :
    ∃ s, Mark A B C D y s ∧ h A B C a b d s = ψ A B C D a b d y := by
  have pick (x y : ℝ) : max x y = x ∨ max x y = y :=
    (le_total y x).imp max_eq_left max_eq_right
  simp only [ψ]
  rcases pick (max (h A B C a b d (c D y)) (h A B C a b d y))
    (max (max (h A B C a b d (clip D y A)) (h A B C a b d (clip D y B)))
      (h A B C a b d (clip D y C))) with hx|hx
  · rw [hx]
    rcases pick (h A B C a b d (c D y)) (h A B C a b d y) with ht|ht
    · exact ⟨_,Or.inl rfl,ht.symm⟩
    · exact ⟨_,Or.inr (Or.inl rfl),ht.symm⟩
  · rw [hx]
    rcases pick (max (h A B C a b d (clip D y A)) (h A B C a b d (clip D y B)))
      (h A B C a b d (clip D y C)) with ht|ht
    · rw [ht]
      rcases pick (h A B C a b d (clip D y A)) (h A B C a b d (clip D y B)) with hr|hr
      · exact ⟨_,Or.inr (Or.inr (Or.inl rfl)),hr.symm⟩
      · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inl rfl))),hr.symm⟩
    · exact ⟨_,Or.inr (Or.inr (Or.inr (Or.inr rfl))),ht.symm⟩

theorem is_best (hy : c D y ≤ y) (hm : Mark A B C D y s)
    (hs : ∀ x, c D y ≤ x → x ≤ y → h A B C a b d x ≤ h A B C a b d s) :
    h A B C a b d s = ψ A B C D a b d y := by
  obtain ⟨x,hx,he⟩ := attain A B C D a b d y
  exact le_antisymm (at_mark hm a b d)
    (he ▸ hs x (inside hy hx).1 (inside hy hx).2)

theorem ψ_upper (hy : c D y ≤ y)
    (hs : ∀ x z, x ≤ z → h A B C a b d x ≤ h A B C a b d z) :
    ψ A B C D a b d y = h A B C a b d y :=
  (is_best hy (Or.inr (Or.inl rfl)) (fun x _ h => hs x y h)).symm

theorem ψ_lower (hy : c D y ≤ y)
    (hs : ∀ x z, x ≤ z → h A B C a b d z ≤ h A B C a b d x) :
    ψ A B C D a b d y = h A B C a b d (c D y) :=
  (is_best hy (Or.inl rfl) (fun x h _ => hs _ x h)).symm

/-- Coefficients using the same side of a quote add exactly. -/
def Agree (x y : ℝ) : Prop := (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)

theorem side_pos {x : ℝ} (l u : ℝ) (h : 0 ≤ x) : side l u x = x*l := if_pos h
theorem side_neg {x : ℝ} (l u : ℝ) (h : x ≤ 0) : side l u x = x*u := by
  rcases h.eq_or_lt with rfl|hx
  · simp [side]
  · exact if_neg (not_le.mpr hx)

theorem agree_zero (x : ℝ) : Agree x 0 := by
  rcases le_total 0 x with h|h
  · exact Or.inl ⟨h,le_rfl⟩
  · exact Or.inr ⟨h,le_rfl⟩

theorem zero_agree (x : ℝ) : Agree 0 x := by
  rcases le_total 0 x with h|h
  · exact Or.inl ⟨le_rfl,h⟩
  · exact Or.inr ⟨le_rfl,h⟩

theorem side_sum (l u : ℝ) (ha : Agree a b) :
    side l u (a+b) = side l u a + side l u b := by
  rcases ha with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [side_pos _ _ (add_nonneg ha hb),side_pos _ _ ha,side_pos _ _ hb,add_mul]
  · rw [side_neg _ _ (add_nonpos ha hb),side_neg _ _ ha,side_neg _ _ hb,add_mul]

theorem h_sum (A B C a b d a' b' d' s : ℝ) :
    h A B C (a+a') (b+b') (d+d') s = h A B C a b d s + h A B C a' b' d' s := by
  unfold h
  ring

theorem ψ_sum {a' b' d' : ℝ}
    (he : ∃ s, Mark A B C D y s ∧
      h A B C a b d s = ψ A B C D a b d y ∧
      h A B C a' b' d' s = ψ A B C D a' b' d' y) :
    ψ A B C D (a+a') (b+b') (d+d') y = ψ A B C D a b d y + ψ A B C D a' b' d' y := by
  apply le_antisymm
  · obtain ⟨s,hm,hx⟩ := attain A B C D (a+a') (b+b') (d+d') y
    rw [← hx,h_sum]
    exact add_le_add (at_mark hm _ _ _) (at_mark hm _ _ _)
  · obtain ⟨s,hm,hs,hs'⟩ := he
    rw [← hs,← hs',← h_sum]
    exact at_mark hm _ _ _

theorem combine {P : Setup A B C D} {a' b' d' : ℝ}
    (h₁ : Pass P a b d) (h₂ : Pass P a' b' d')
    (ha : Agree a a') (hb : Agree b b') (hd : Agree d d')
    (he : ∀ y, Grid A B C D y → ∃ s, Mark A B C D y s ∧
      h A B C a b d s = ψ A B C D a b d y ∧
      h A B C a' b' d' s = ψ A B C D a' b' d' y) :
    Pass P (a+a') (b+b') (d+d') := by
  have hs : rhs P.q (a+a') (b+b') (d+d') = rhs P.q a b d + rhs P.q a' b' d' := by
    unfold rhs
    rw [side_sum _ _ ha,side_sum _ _ hb,side_sum _ _ hd]
    ring
  have hh : P.N (ψ A B C D (a+a') (b+b') (d+d')) (a+a'+(b+b')+(d+d')) =
      P.N (fun x => ψ A B C D a b d x + ψ A B C D a' b' d' x)
        (a+b+d+(a'+b'+d')) :=
    P.linN.congr (fun y hy => ψ_sum (he y hy)) (by ring)
  unfold Pass
  rw [hs,hh,P.linN.add]
  exact add_le_add h₁ h₂

private theorem eval_three {L : Form} (hl : Linear A B C D L)
    {p q k u v w : ℝ}
    (hf : ∀ y, Grid A B C D y → ψ A B C D a b d y = u*c p y + v*c q y + w*c k y)
    (ht : a+b+d = u+v+w) :
    L (ψ A B C D a b d) (a+b+d) =
      u*L (c p) 1 + v*L (c q) 1 + w*L (c k) 1 := by
  have h₀ : L (ψ A B C D a b d) (a+b+d) =
      L (fun y => (u*c p y + v*c q y) + w*c k y) (u*1+v*1+w*1) :=
    hl.congr hf (by simpa using ht)
  rw [h₀,hl.add,hl.add,hl.smul,hl.smul,hl.smul]

/-- The only coefficient that might be negative sits at the grid node k.
The positive terms may involve arbitrary non-grid switch points. -/
theorem direct (P : Setup A B C D) {p q k u v w : ℝ}
    (hk : Grid A B C D k) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : a+b+d = u+v+w)
    (hf : ∀ y, Grid A B C D y → ψ A B C D a b d y = u*c p y + v*c q y + w*c k y) :
    Pass P a b d := by
  unfold Pass
  rw [eval_three P.linN hf ht]
  rcases le_total (P.M (c k) 1) (P.L (c k) 1) with hm|hm
  · have h₁ := P.passL a b d
    rw [eval_three P.linL hf ht] at h₁
    rw [P.exactK k hk,max_eq_left hm]
    exact h₁.trans (add_le_add_right
      (add_le_add (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (P.dom p)) hu)
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (P.dom q)) hv)) _)
  · have h₁ := P.passM a b d
    rw [eval_three P.linM hf ht] at h₁
    rw [P.exactK k hk,max_eq_right hm]
    exact h₁.trans (add_le_add_right
      (add_le_add (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (P.dom p)) hu)
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (P.dom q)) hv)) _)

theorem direct_two (P : Setup A B C D) {p k u w : ℝ}
    (hk : Grid A B C D k) (hu : 0 ≤ u)
    (ht : a+b+d = u+w)
    (hf : ∀ y, Grid A B C D y → ψ A B C D a b d y = u*c p y + w*c k y) :
    Pass P a b d := by
  apply direct P (p:=p) (q:=k) (u:=u) (v:=0) (w:=w) hk hu le_rfl (by simpa using ht)
  intro y hy
  simpa using hf y hy

theorem a_grid : Grid A B C D A := by simp [Grid]
theorem b_grid : Grid A B C D B := by simp [Grid]
theorem c_grid : Grid A B C D C := by simp [Grid]
theorem u_grid : Grid A B C D (A+D) := by simp [Grid]
theorem v_grid : Grid A B C D (B+D) := by simp [Grid]
theorem w_grid : Grid A B C D (C+D) := by simp [Grid]

theorem exists_switch {l r : ℝ} (hlr : l ≤ r)
    (hl : h A B C a b d l ≤ h A B C a b d (c D l))
    (hr : h A B C a b d (c D r) ≤ h A B C a b d r) :
    ∃ t, l ≤ t ∧ t ≤ r ∧ h A B C a b d (c D t) = h A B C a b d t := by
  have hc (k : ℝ) : Continuous (c k) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hh : Continuous (h A B C a b d) :=
    ((continuous_const.mul (hc A)).add (continuous_const.mul (hc B))).add
      (continuous_const.mul (hc C))
  have hm : Continuous (fun t => h A B C a b d t - h A B C a b d (c D t)) :=
    hh.sub (hh.comp (hc D))
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc hlr hm.continuousOn
    (show (0:ℝ) ∈ Set.Icc (h A B C a b d l - h A B C a b d (c D l))
      (h A B C a b d r - h A B C a b d (c D r)) from
        ⟨sub_nonpos.mpr hl,sub_nonneg.mpr hr⟩)
  exact ⟨t,ht,ht',(sub_eq_zero.mp he).symm⟩

end
end Lower.Strip
