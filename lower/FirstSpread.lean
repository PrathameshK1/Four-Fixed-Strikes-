import lower.FirstMarks

/-! A spread about J changes no grid call except the one at J. When J is
the last node the right endpoint is realized by adding one unit of excess
to a unit atom at (J,J). This treats the two cases with one direction. -/
namespace Lower.Frame.FirstGap
noncomputable section
variable {F : Frame} {S : Row → Prop} {J L : ℝ}
variable (q : F.FirstGap S J L)
include q

private lemma next_point :
    ∃ (K : ℝ) (v : Row), J < K ∧ (∀ k ∈ F.G, J < k → K ≤ k) ∧
      (∀ y s, 0 ≤ cell y s v) ∧ F.total v = 1 ∧ (Fixed S tail → tail v = 0) ∧
      (∀ k ∈ F.G, F.Xc k v = c k K ∧ F.P k v = c k K) := by
  rcases (F.limits q.jmem).2.eq_or_lt with top | lt
  · have varies : ¬ Fixed S tail := by
      intro fixed
      apply q.varying q.jpos le_rfl
      intro u v hu hv
      rw [top, F.high, F.high, fixed u v hu hv]
    have upper (k : ℝ) (hk : k ∈ F.G) : k ≤ J := (F.limits hk).2.trans top.ge
    have diag := F.pure q.jmem
    refine ⟨J+1, atom J J + ray, lt_add_one J, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun k hk jk => ((not_le.mpr jk) (upper k hk)).elim
    · intro y s
      rw [map_add, cell_ray, add_zero]
      exact cell_nonneg ..
    · rw [map_add, F.tot_atom diag, F.tot_ray, add_zero]
    · exact fun fixed => (varies fixed).elim
    · intro k hk
      have kj := upper k hk
      rw [map_add, map_add, F.x_atom diag, F.p_atom diag, F.x_ray, F.p_ray,
        above kj, above (kj.trans (lt_add_one J).le)]
      constructor <;> ring
  · let T := F.G.filter (J < ·)
    have ne : T.Nonempty := ⟨F.H, Finset.mem_filter.mpr ⟨F.top, lt⟩⟩
    let K := T.min' ne
    have km : K ∈ F.G ∧ J < K := Finset.mem_filter.mp (Finset.min'_mem T ne)
    have diag := F.pure km.1
    exact ⟨K, atom K K, km.2, fun k hk jk => Finset.min'_le T k
      (Finset.mem_filter.mpr ⟨hk, jk⟩), fun y s => cell_nonneg y s K K,
      F.tot_atom diag, fun _ => tail_atom K K, fun k _ => ⟨F.x_atom diag k, F.p_atom diag k⟩⟩

/-- If the premium at J varied, spreading (J,J) would create the
forbidden cell (L,L). This also covers J = H. -/
lemma fixed_at_first : Fixed S (F.P J) := by
  by_contra varies
  obtain ⟨K, v, jk, nextK, nonneg, norm, excess, prices⟩ := q.next_point
  have l := F.pure q.lmem
  have j := F.pure q.jmem
  let d := (K-J) • atom L L + (J-L) • v - (K-L) • atom J J
  have preserve (k : ℝ) (hk : k ∈ F.G) (ne : k ≠ J) :
      F.Xc k d = 0 ∧ F.P k d = 0 := by
    have identity : (K-J)*c k L + (J-L)*c k K - (K-L)*c k J = 0 := by
      rcases q.adjacent k hk with kl | kj
      · rw [above kl, above (kl.trans (q.lj.trans jk).le), above (kl.trans q.lj.le)]
        ring
      · have kk := nextK k hk (lt_of_le_of_ne kj ne.symm)
        rw [below (q.lj.le.trans kj), below kk, below kj]
        ring
    obtain ⟨x, p⟩ := prices k hk
    simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.x_atom l, F.x_atom j,
      F.p_atom l, F.p_atom j, x, p]
    exact ⟨identity, identity⟩
  have step : F.Step S d := by
    constructor
    · intro y t _ no
      simp only [d, map_add, map_sub, map_smul, smul_eq_mul, cell_erase q.diagonal no,
        mul_zero, sub_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr jk.le) (cell_nonneg ..))
        (mul_nonneg (sub_nonneg.mpr q.lj.le) (nonneg y t))
    · simp only [d, map_add, map_sub, map_smul, smul_eq_mul, F.tot_atom l, F.tot_atom j, norm]
      ring
    · exact fun fixed => (q.varies fixed).elim
    · intro fixed
      simp [d, excess fixed]
    · intro k hk fixed
      have ne : k ≠ J := by
        rintro rfl
        exact q.varying q.jpos le_rfl fixed
      exact (preserve k hk ne).1
    · intro k hk _ fixed
      have ne : k ≠ J := by
        rintro rfl
        exact varies fixed
      exact (preserve k hk ne).2
  apply q.forbid q.lpos q.lj step l
  simp only [d, map_add, map_sub, map_smul, smul_eq_mul, cell_atom, if_pos rfl, if_true, if_neg q.lj.ne,
    mul_one, mul_zero, sub_zero]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr jk)
    (mul_nonneg (sub_nonneg.mpr q.lj.le) (nonneg L L))

end
end Lower.Frame.FirstGap
