import lower.Laws

/-!
A nonnegative convex call curve with slopes in [−1,0] admits a discrete
majorant on every nonempty finite grid, with equality at every grid point.
The construction below inserts the smallest node into a suffix. Its new
mass is the change from slope −1 to the first secant slope. The reserve
inequality records that this much mass is available at the old minimum.
-/
namespace Lower
noncomputable section
namespace Hull

private structure Curve (f : ℝ → ℝ) : Prop where
  nonneg (x : ℝ) : 0 ≤ f x
  dec (x y : ℝ) : x ≤ y → f y ≤ f x
  lip (x y : ℝ) : x ≤ y → f x ≤ f y + (y - x)
  chord (x t y : ℝ) : x ≤ t → t ≤ y →
    (y - x) * f t ≤ (y - t) * f x + (t - x) * f y

private theorem kernel (s : ℝ) : Curve (fun k => c k s) := by
  constructor
  · intro x
    exact le_max_right _ _
  · intro x y h
    exact max_le_max (sub_le_sub_left h s) le_rfl
  · intro x y h
    change max (s - x) 0 ≤ max (s - y) 0 + (y - x)
    apply max_le
    · linarith [le_max_left (s-y) (0 : ℝ)]
    · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr h)
  · intro x t y hx hy
    have h₁ := sub_nonneg.mpr hy
    have h₂ := sub_nonneg.mpr hx
    change (y-x) * c t s ≤ (y-t) * c x s + (t-x) * c y s
    rcases le_total t s with hs | hs
    · rw [show c t s = s-t from max_eq_left (sub_nonneg.mpr hs)]
      calc
        _ = (y-t) * (s-x) + (t-x) * (s-y) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) h₂)
    · rw [show c t s = 0 from max_eq_right (sub_nonpos.mpr hs), mul_zero]
      exact add_nonneg (mul_nonneg h₁ (le_max_right _ _)) (mul_nonneg h₂ (le_max_right _ _))

private theorem curveX {G : Finset ℝ} {u : Law} (hu : Good G u) : Curve (X G u) := by
  constructor
  · intro x
    simp only [X, eval, mul_one]
    exact add_nonneg (Finset.sum_nonneg fun s hs =>
      mul_nonneg (hu.1 s hs) ((kernel s).nonneg x)) hu.2.2
  · intro x y h
    simp only [X, eval, mul_one]
    exact add_le_add (Finset.sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_left ((kernel s).dec x y h) (hu.1 s hs)) le_rfl
  · intro x y h
    have H : (∑ s ∈ G, u.p s * c x s) ≤ ∑ s ∈ G, u.p s * (c y s + (y-x)) :=
      Finset.sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left ((kernel s).lip x y h) (hu.1 s hs)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hu.2.1, one_mul] at H
    simp only [X, eval, mul_one]
    linarith only [H]
  · intro x t y hx hy
    have H : (y-x) * (∑ s ∈ G, u.p s * c t s) ≤
        (y-t) * (∑ s ∈ G, u.p s * c x s) + (t-x) * (∑ s ∈ G, u.p s * c y s) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s hs => ?_
      simpa only [mul_add, mul_left_comm (u.p s)] using
        mul_le_mul_of_nonneg_left ((kernel s).chord x t y hx hy) (hu.1 s hs)
    simp only [X, eval, mul_one]
    linarith only [H]

private theorem envelope {f g : ℝ → ℝ} (hf : Curve f) (hg : Curve g) :
    Curve (fun x => max (f x) (g x)) := by
  constructor
  · intro x
    exact (hf.nonneg x).trans (le_max_left _ _)
  · intro x y h
    exact max_le_max (hf.dec x y h) (hg.dec x y h)
  · intro x y h
    exact max_le ((hf.lip x y h).trans (add_le_add (le_max_left _ _) le_rfl))
      ((hg.lip x y h).trans (add_le_add (le_max_right _ _) le_rfl))
  · intro x t y hx hy
    rcases max_choice (f t) (g t) with e | e
    · rw [e]
      exact (hf.chord x t y hx hy).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hy))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hx)))
    · rw [e]
      exact (hg.chord x t y hx hy).trans (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hy))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hx)))

private structure Realizes (G : Finset ℝ) (f : ℝ → ℝ) (u : Law) : Prop where
  good : Good G u
  above (k : ℝ) : f k ≤ X G u k
  nodal (k : ℝ) : k ∈ G → X G u k = f k
  /-- Extending the first segment to the left of the grid stays below the curve. -/
  reserve (b : ℝ) : b ∈ G → (∀ y ∈ G, b ≤ y) →
    ∀ a, a < b → f b + (1 - u.p b) * (b-a) ≤ f a

private theorem singleton {f : ℝ → ℝ} (hf : Curve f) (a : ℝ) :
    ∃ u, Realizes {a} f u := by
  let w : Law := ⟨fun _ => 1, f a⟩
  have price (k : ℝ) : X {a} w k = c k a + f a := by simp [X, eval, w]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · simp [Good, w, hf.nonneg a]
  · intro k
    rw [price]
    rcases le_total k a with h | h
    · rw [show c k a = a-k from max_eq_left (sub_nonneg.mpr h), add_comm]
      exact hf.lip k a h
    · rw [show c k a = 0 from max_eq_right (sub_nonpos.mpr h), zero_add]
      exact hf.dec a k h
  · intro k h
    have e := Finset.mem_singleton.mp h
    subst k
    simp [price, c]
  · intro b _ _ t ht
    simpa [w] using hf.dec t b ht.le

private def move (u : Law) (a b d : ℝ) : Law where
  p y := if y = a then d else u.p y - (if y = b then d else 0)
  r := u.r

private theorem move_sum {G : Finset ℝ} {a b : ℝ} (ha : a ∉ G) (hb : b ∈ G)
    (u : Law) (d : ℝ) (g : ℝ → ℝ) :
    (∑ y ∈ insert a G, (move u a b d).p y * g y) =
      d * g a + ((∑ y ∈ G, u.p y * g y) - d * g b) := by
  have aux : (∑ y ∈ G, (move u a b d).p y * g y) =
      ∑ y ∈ G, (u.p y * g y - (if y = b then d * g y else 0)) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have h : y ≠ a := fun e => ha (e ▸ hy)
    by_cases e : y = b <;> simp [move, h, e, sub_mul, show b ≠ a from fun t => ha (t ▸ hb)]
  rw [Finset.sum_insert ha, aux, Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hb]
  simp [move]

private theorem move_good {G : Finset ℝ} {a b d : ℝ} {u : Law}
    (ha : a ∉ G) (hb : b ∈ G) (hu : Good G u) (hd : 0 ≤ d) (hdu : d ≤ u.p b) :
    Good (insert a G) (move u a b d) := by
  refine ⟨?_, ?_, hu.2.2⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with e | ey
    · simpa [move, e] using hd
    · have h : y ≠ a := fun e => ha (e ▸ ey)
      simp only [move, if_neg h]
      by_cases e : y = b
      · simpa [e] using sub_nonneg.mpr hdu
      · simpa [e] using hu.1 y ey
  · have H := move_sum ha hb u d (fun _ => 1)
    simp only [mul_one, hu.2.1] at H
    linarith only [H]

private theorem move_price {G : Finset ℝ} {a b : ℝ} (ha : a ∉ G) (hb : b ∈ G)
    (u : Law) (d k : ℝ) :
    X (insert a G) (move u a b d) k = X G u k + d * (c k a - c k b) := by
  unfold X eval
  rw [move_sum ha hb]
  change d * c k a + ((_ : ℝ) - d * c k b) + u.r * 1 = _
  ring

private theorem left_price {G : Finset ℝ} {u : Law} (hu : Good G u)
    {b k : ℝ} (hmin : ∀ y ∈ G, b ≤ y) (hk : k ≤ b) :
    X G u k = X G u b + (b-k) := by
  have aux : (∑ y ∈ G, u.p y * c k y) =
      (∑ y ∈ G, u.p y * c b y) + (∑ y ∈ G, u.p y) * (b-k) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hby := hmin y hy
    rw [show c k y = y-k from max_eq_left (sub_nonneg.mpr (hk.trans hby)),
      show c b y = y-b from max_eq_left (sub_nonneg.mpr hby)]
    ring
  simp only [X, eval, aux, hu.2.1, one_mul]
  ring

private theorem extend {G : Finset ℝ} {f : ℝ → ℝ} {u : Law} {a b : ℝ}
    (hf : Curve f) (hu : Realizes G f u)
    (ha : ∀ y ∈ G, a < y) (hb : b ∈ G) (hmin : ∀ y ∈ G, b ≤ y) :
    ∃ w, Realizes (insert a G) f w := by
  have hag : a ∉ G := fun h => (lt_irrefl a) (ha a h)
  have hab := ha b hb
  have hba := sub_pos.mpr hab
  -- The first secant slope is d - 1. Moving d units from b to a realizes this slope.
  let d := (f b + (b-a) - f a) / (b-a)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (hf.lip a b hab.le)) hba.le
  have hdu : d ≤ u.p b := by
    apply (div_le_iff₀ hba).mpr
    linarith only [hu.reserve b hb hmin a hab]
  have he : f a = f b + (1-d) * (b-a) := by
    have h : d * (b-a) = f b + (b-a) - f a := div_mul_cancel₀ _ hba.ne'
    linarith only [h]
  let w := move u a b d
  have hw : Good (insert a G) w := move_good hag hb hu.good hd hdu
  have right (k : ℝ) (hk : b ≤ k) : X (insert a G) w k = X G u k := by
    unfold w
    rw [move_price hag hb, show c k a = 0 from max_eq_right (sub_nonpos.mpr (hab.le.trans hk)),
      show c k b = 0 from max_eq_right (sub_nonpos.mpr hk)]
    ring
  have mid (k : ℝ) (hk : a ≤ k) (hkb : k ≤ b) :
      X (insert a G) w k = f b + (1-d) * (b-k) := by
    unfold w
    rw [move_price hag hb, left_price hu.good hmin hkb, hu.nodal b hb,
      show c k a = 0 from max_eq_right (sub_nonpos.mpr hk),
      show c k b = b-k from max_eq_left (sub_nonneg.mpr hkb)]
    ring
  have atA : X (insert a G) w a = f a := (mid a le_rfl hab.le).trans he.symm
  have hma : ∀ y ∈ insert a G, a ≤ y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with e | h
    · exact e.ge
    · exact (ha y h).le
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · intro k
    rcases le_total k a with hk | hk
    · rw [left_price hw hma hk, atA]
      exact hf.lip k a hk
    rcases le_total b k with hkb | hkb
    · rw [right k hkb]
      exact hu.above k
    rw [mid k hk hkb]
    apply le_of_mul_le_mul_left _ hba
    have h := hf.chord a k b hk hkb
    rw [he] at h
    linarith only [h]
  · intro k hk
    rcases Finset.mem_insert.mp hk with e | h
    · subst k
      exact atA
    · rw [right k (hmin k h), hu.nodal k h]
  · intro v hv hleast t ht
    have e : v = a := le_antisymm (hleast a (Finset.mem_insert_self _ _)) (hma v hv)
    subst v
    have hm : w.p a = d := by simp [w, move]
    rw [hm]
    apply le_of_mul_le_mul_left _ hba
    have h := hf.chord t a b ht.le hab.le
    rw [he] at h ⊢
    linarith only [h]

private theorem realize {f : ℝ → ℝ} (hf : Curve f) (G : Finset ℝ) :
    G.Nonempty → ∃ u, Realizes G f u := by
  induction G using Finset.induction_on_min with
  | h0 => simp
  | step a S ha ih =>
    intro _
    by_cases hs : S.Nonempty
    · obtain ⟨u, hu⟩ := ih hs
      exact extend hf hu ha (S.min'_mem hs) (fun y hy => S.min'_le y hy)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact singleton hf a

end Hull

/-- Interpolate the maximum at grid nodes and dominate it at every real strike. -/
theorem hasMax (G : Finset ℝ) : HasMax G := by
  intro u v hu hv
  have hs : G.Nonempty := by
    by_contra h
    have e := Finset.not_nonempty_iff_eq_empty.mp h
    have t := hu.2.1
    simp [e] at t
  obtain ⟨w, hw⟩ := Hull.realize (Hull.envelope (Hull.curveX hu) (Hull.curveX hv)) G hs
  exact ⟨w, hw.good, hw.above, hw.nodal⟩

end
end Lower
