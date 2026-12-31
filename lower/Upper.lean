import lower.Cells

/-!
A missing upper anchor fixes the excess on a flexible slice.
The extrema below range over the union of the supports of all feasible
assignments. No common relative-interior assignment is needed.
-/
namespace Lower.Frame
noncomputable section

variable {F : Frame} {S : Row → Prop}

/-- Above every occupied shadow, a shadow call equals the excess. -/
private lemma shadow_bound (h : F.Flex S) (varies : ¬ Fixed S tail) {J k : ℝ}
    (hi : ∀ y, F.Seen S y → y ≤ J) (fixed : Fixed S (F.Xc k)) : k < J := by
  by_contra! le
  have same (u : Row) (hu : S u) : F.Xc k u = tail u := by
    rw [F.x_eval, Finset.sum_eq_zero, zero_add]
    intro y hy
    by_cases seen : F.Seen S y
    · rw [c, max_eq_right (sub_nonpos.mpr ((hi y seen).trans le)), mul_zero]
    · rw [h.missing hu hy seen, zero_mul]
  exact varies fun u v hu hv => (same u hu).symm.trans ((fixed u v hu hv).trans (same v hv))

/-- The same observation applies to settlement calls. -/
private lemma mark_bound (h : F.Flex S) (varies : ¬ Fixed S tail) {s k : ℝ}
    (hi : ∀ y t, F.Occurs S y t → t ≤ s) (fixed : Fixed S (F.P k)) : k < s := by
  by_contra! le
  have same (u : Row) (hu : S u) : F.P k u = tail u := by
    rw [F.p_eval, Finset.sum_eq_zero, zero_add]
    intro y hy
    apply Finset.sum_eq_zero
    intro t ht
    by_cases occ : F.Occurs S y t
    · rw [c, max_eq_right (sub_nonpos.mpr ((hi y t occ).trans le)), mul_zero]
    · rw [h.blank hu ⟨hy, ht⟩ occ, zero_mul]
  exact varies fun u v hu hv => (same u hu).symm.trans ((fixed u v hu hv).trans (same v hv))

/-- Maximize the mark at the largest occupied shadow. A swap with any larger
mark elsewhere would contradict this restricted maximum. -/
private lemma highest_mark (h : F.Flex S) {J : ℝ}
    (hi : ∀ y, F.Seen S y → y ≤ J) (seen : F.Seen S J) :
    ∃ s, F.Occurs S J s ∧ ∀ y t, F.Occurs S y t → t ≤ s := by
  classical
  let T := (F.M J).filter (F.Occurs S J)
  obtain ⟨a, ha⟩ := seen
  have ne : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha.1.2, ha⟩⟩
  let s := T.max' ne
  have hs : F.Occurs S J s := (Finset.mem_filter.mp (Finset.max'_mem T ne)).2
  refine ⟨s, hs, ?_⟩
  intro y t ht
  by_contra! hst
  have hy := hi y ⟨t, ht⟩
  obtain ⟨hJ, hsm, ⟨hjs, h0s⟩, _⟩ := F.valid_iff.mp hs.1
  obtain ⟨hgy, htm, ⟨_, h0t⟩, hty⟩ := F.valid_iff.mp ht.1
  have jt : F.Valid J t := F.valid_iff.mpr
    ⟨hJ, htm, ⟨hjs.trans hst.le, h0t⟩, hty.trans hy⟩
  have ys : F.Valid y s := F.valid_iff.mpr
    ⟨hgy, hsm, ⟨by linarith only [hy, hjs], h0s⟩, hst.le.trans hty⟩
  exact (not_le.mpr hst) (Finset.le_max' T t (Finset.mem_filter.mpr ⟨jt.2, h.swap hs ht jt ys⟩))

/-- Move D units from (J,s) to the top. Splitting between the two legal
marks C and H realizes the mark s + H - J without enlarging the mark grid.
The lost excess exactly cancels the increase in shadow first moment. -/
private lemma make_top {J s : ℝ} (occ : F.Occurs S J s) (left : 0 < J) (right : J < F.H)
    (varies : ¬ Fixed S tail)
    (xbound : ∀ k, Fixed S (F.Xc k) → k < J)
    (pbound : ∀ k, Fixed S (F.P k) → k < s) :
    ∃ d, F.Step S d ∧ F.mass F.H d = F.D := by
  have bot : F.Valid F.H F.C :=
    F.valid_iff.mpr ⟨F.top, Or.inl F.memC, ⟨by simp [H], F.posC.le⟩, F.CH.le⟩
  have top := F.pure F.top
  obtain ⟨_, _, ⟨hjs, _⟩, hsj⟩ := F.valid_iff.mp occ.1
  let d := (J-s) • atom F.H F.C + (s+F.D-J) • atom F.H F.H -
    F.D • atom J s - (F.D*(F.H-J)) • ray
  refine ⟨d, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y t _ missing
    simp only [d, map_add, map_sub, map_smul, smul_eq_mul, cell_erase occ missing,
      cell_ray, mul_zero, sub_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hsj) (cell_nonneg ..))
      (mul_nonneg (by linarith only [hjs]) (cell_nonneg ..))
  · simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.tot_atom bot, F.tot_atom top,
      F.tot_atom occ.1, F.tot_ray]
    ring
  · intro _
    have hH : 0 < F.H := left.trans right
    simp [d, F.m_atom bot, F.m_atom top, F.m_atom occ.1, left.ne, hH.ne]
  · exact fun fixed => (varies fixed).elim
  · intro k _ fixed
    have kj := (xbound k fixed).le
    have kh := kj.trans right.le
    simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.x_atom bot, F.x_atom top,
      F.x_atom occ.1, F.x_ray, c, max_eq_left (sub_nonneg.mpr kj),
      max_eq_left (sub_nonneg.mpr kh)]
    ring
  · intro k _ kc fixed
    have ks := (pbound k fixed).le
    have kh := kc.trans F.CH.le
    simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.p_atom bot, F.p_atom top,
      F.p_atom occ.1, F.p_ray, c, max_eq_left (sub_nonneg.mpr kc),
      max_eq_left (sub_nonneg.mpr ks), max_eq_left (sub_nonneg.mpr kh)]
    unfold H
    ring
  · simp [d, F.m_atom bot, F.m_atom top, F.m_atom occ.1, right.ne']

/-- On a flexible slice, the absence of the top shadow forces constant excess. -/
theorem upper_fixed (h : F.Flex S) (absent : ∀ u, S u → F.mass F.H u = 0) :
    Fixed S tail := by
  classical
  by_contra varies
  have ex : ∃ y, F.Seen S y := by
    by_contra! none
    exact lt_irrefl 0 (shadow_bound (J := 0) h varies (fun y hy => (none y hy).elim) h.mean)
  let Y := F.G.filter (F.Seen S)
  have ne : Y.Nonempty := by
    obtain ⟨y, a, ha⟩ := ex
    exact ⟨y, Finset.mem_filter.mpr ⟨ha.1.1, a, ha⟩⟩
  let J := Y.max' ne
  have jm : J ∈ F.G ∧ F.Seen S J := Finset.mem_filter.mp (Finset.max'_mem Y ne)
  have hi (y : ℝ) (hy : F.Seen S y) : y ≤ J := by
    obtain ⟨t, ht⟩ := hy
    exact Finset.le_max' Y y (Finset.mem_filter.mpr ⟨ht.1.1, t, ht⟩)
  have left := shadow_bound h varies hi h.mean
  have right : J < F.H := by
    refine lt_of_le_of_ne (F.limits jm.1).2 ?_
    intro eq
    obtain ⟨u, hu, pos⟩ := (h.seen_iff jm.1).mp jm.2
    rw [eq, absent u hu] at pos
    exact lt_irrefl _ pos
  obtain ⟨s, occ, high⟩ := highest_mark h hi jm.2
  obtain ⟨d, step, gain⟩ := make_top occ left right varies
    (fun _ => shadow_bound h varies hi) (fun _ => mark_bound h varies high)
  have zero := h.fixed step (F.mass F.H)
    (fun u v hu hv => (absent u hu).trans (absent v hv).symm)
  exact F.hD.ne (zero.symm.trans gain)

end
end Lower.Frame
