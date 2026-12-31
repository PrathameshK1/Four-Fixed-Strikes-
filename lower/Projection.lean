import lower.ProjectionCompact

/-!
# One-date projection for three quoted calls

The attained price triples form a compact convex set. Its support in direction
`(a,b,d)` is the finite law applied to the exact strip envelope, including the
excess term. Strong separation from the quote box would violate one of the
tests. This covers zero quote widths and vanishing shadow masses.
-/
namespace Lower
noncomputable section
namespace Project

def box (q : Quotes) : Set Triple :=
  Set.Icc q.bidA q.askA ×ˢ (Set.Icc q.bidB q.askB ×ˢ Set.Icc q.bidC q.askC)

theorem box_convex (q : Quotes) : Convex ℝ (box q) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

theorem box_closed (q : Quotes) : IsClosed (box q) :=
  isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)

private theorem side_lower {l u x : ℝ} (hx : l ≤ x ∧ x ≤ u) (a : ℝ) :
    side l u a ≤ a*x := by
  unfold side
  split
  · exact mul_le_mul_of_nonneg_left hx.1 (by assumption)
  · exact mul_le_mul_of_nonpos_left hx.2 (by linarith)

theorem rhs_lower {q : Quotes} {x : Triple} (hx : x ∈ box q) (a b d : ℝ) :
    rhs q a b d ≤ dot a b d x :=
  add_le_add (add_le_add (side_lower hx.1 a) (side_lower hx.2.1 b))
    (side_lower hx.2.2 d)

private theorem end_side {l u : ℝ} (h : l ≤ u) (a : ℝ) :
    ∃ x ∈ Set.Icc l u, side l u a = a*x := by
  unfold side
  split
  · exact ⟨l, ⟨le_rfl, h⟩, rfl⟩
  · exact ⟨u, ⟨h, le_rfl⟩, rfl⟩

theorem rhs_attained (q : Quotes) (a b d : ℝ) :
    ∃ t ∈ box q, rhs q a b d = dot a b d t := by
  obtain ⟨x,hx,ex⟩ := end_side q.widthA a
  obtain ⟨y,hy,ey⟩ := end_side q.widthB b
  obtain ⟨z,hz,ez⟩ := end_side q.widthC d
  refine ⟨(x,y,z), ⟨hx,hy,hz⟩, ?_⟩
  unfold rhs
  rw [ex, ey, ez]
  rfl

theorem functional_dot (L : Triple →L[ℝ] ℝ) :
    ∃ a b d, ∀ x, L x = dot a b d x := by
  refine ⟨L (1,0,0), L (0,1,0), L (0,0,1), ?_⟩
  rintro ⟨x,y,z⟩
  have hd : (x,y,z) = x • ((1,0,0) : Triple) + y • ((0,1,0) : Triple) +
      z • ((0,0,1) : Triple) := by
    ext <;> simp
  calc
    L (x,y,z) = L (x • ((1,0,0) : Triple) + y • ((0,1,0) : Triple) +
      z • ((0,0,1) : Triple)) := congrArg L hd
    _ = _ := by
      rw [map_add, map_add, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, dot]
      ring

end Project

open Project in
/-- For a given grid law and excess, the one-date strip tests exactly characterize
the existence of a common settlement assignment meeting all three quotes. -/
theorem projection {A B C D : ℝ} (hA : 0 ≤ A) (hB : A < B) (hC : B < C)
    (hD : 0 < D) : Projection A B C D := by
  intro q u hu
  constructor
  · rintro ⟨w,hw,hbox⟩ a b d
    have hm : price A B C D u w ∈ box q := hbox
    exact (rhs_lower hm a b d).trans (price_le hB hC hw a b d)
  · intro tests
    by_contra bad
    have hdis : Disjoint (attainable A B C D u) (box q) := by
      rw [Set.disjoint_left]
      rintro _ ⟨w,hw,rfl⟩ hbox
      exact bad ⟨w, assigned_of_mem hw, hbox⟩
    obtain ⟨L,l,r,hleft,hlr,hright⟩ :=
      geometric_hahn_banach_compact_closed
        (convex_attainable A B C D u) (compact_attainable A B C D u)
        (box_convex q) (box_closed q) hdis
    obtain ⟨a,b,d,hL⟩ := functional_dot L
    obtain ⟨w,hw,hmax⟩ := price_attained hA hB hC hD hu a b d
    obtain ⟨t,ht,hmin⟩ := rhs_attained q a b d
    have low : L (price A B C D u w) < l := hleft _ ⟨w,hw,rfl⟩
    have high : r < L t := hright _ ht
    rw [hL,hmax] at low
    rw [hL,← hmin] at high
    exact (not_lt_of_ge (tests a b d)) ((low.trans hlr).trans high)

end
end Lower
