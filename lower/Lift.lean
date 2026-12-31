import lower.Variations

/-! Splicing makes every active calendar constraint constant. Thus a
perturbation of just one date is a direction of the joint system. -/
namespace Lower.Frame
noncomputable section

variable {F : Frame} {n a : ℕ} {m : ℝ} {Q : Panel n} {w : Plan n}

set_option maxHeartbeats 800000 in
private theorem local_direction {i : Fin n}
    (h : F.Step (F.Choices Q a m i) (w.1 i)) :
    (F.localRule Q i).along (F.Slice Q a m) w := by
  have vert (k : ℝ) (hk : k ∈ F.G) (lim : k ≤ F.C) (l r : ℝ) :
      (Rule.between ((F.P k).comp (date i)) l r).along (F.Slice Q a m) w := by
    apply Rule.between_move
    intro fixed
    simp only [Fixed,LinearMap.comp_apply,date_apply] at fixed ⊢
    apply h.quote k hk lim
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact fixed x y hx hy
  simp only [localRule,Rule.both,Rule.each,Rule.ge,Rule.eq,LinearMap.comp_apply,date_apply]
  refine ⟨⟨?_,h.norm,?_⟩,vert _ F.memA (F.AB.trans F.BC).le _ _,
    vert _ F.memB F.BC.le _ _,vert _ F.memC le_rfl _ _⟩
  · intro y hy s hs zero
    apply h.cells y s ⟨hy,hs⟩
    rintro ⟨_,_,⟨x,hx,rfl⟩,pos⟩
    exact (ne_of_gt pos) (zero x hx)
  · intro hz
    refine le_of_eq (h.endR ?_).symm
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact (hz x hx).trans (hz y hy).symm

private theorem cal_direction (cl : F.Joins) {i j : Fin n} (hij : i < j)
    (di : F.Step (F.Choices Q a m i) (w.1 i))
    (dj : F.Step (F.Choices Q a m j) (w.1 j)) :
    (F.calRule i j).along (F.Slice Q a m) w := by
  simp only [calRule,Rule.each,Rule.ge,LinearMap.sub_apply,LinearMap.comp_apply,date_apply]
  intro k hk tight
  have eq : ∀ x, F.Slice Q a m x → F.Xc k (x.1 i) = F.Xc k (x.1 j) :=
    fun x hx => (sub_eq_zero.mp (tight x hx)).symm
  obtain ⟨fi,fj⟩ := calendar cl hij hk eq
  change 0 ≤ F.Xc k (w.1 j) - F.Xc k (w.1 i)
  rw [di.cal k hk fi,dj.cal k hk fj,sub_zero]

private theorem flag_direction {i : Fin n} {b : Bool} (he : (i,b) ∈ F.deleted Q a)
    (h : F.Step (F.Choices Q a m i) (w.1 i)) : F.cut b (w.1 i) = 0 := by
  have fixed : Fixed (F.Choices Q a m i) (F.cut b) := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact (hx.keeps i b he).trans (hy.keeps i b he).symm
  cases b <;> simp only [cut,Bool.false_eq_true,if_true,if_false] at fixed ⊢
  · exact h.at0 fixed
  · exact h.endR fixed

private theorem allowed (cl : F.Joins) (hm : w.2 = 0)
    (step : ∀ i, F.Step (F.Choices Q a m i) (w.1 i)) :
    (F.sliceRule Q a m).along (F.Slice Q a m) w := by
  simp only [sliceRule,Rule.both,checks,Rule.slope_every,Rule.eq,Rule.each,LinearMap.sub_apply,LinearMap.comp_apply,date_apply,mean_apply]
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_⟩,hm⟩
  · exact fun i => local_direction (step i)
  · exact Rule.between_move (fun _ => hm)
  · intro i
    change F.Xc 0 (w.1 i) - w.2 = 0
    rw [(step i).cal _ F.zero (F.choices_mean Q a m i),hm,sub_zero]
  · intro i j hj
    exact cal_direction cl (Finset.mem_filter.mp hj).2 (step i) (step j)
  · rintro ⟨i,b⟩ he
    exact flag_direction ((F.flagged Q a (i,b)).mp he) (step i)

private theorem zero_step (F : Frame) (S : Row → Prop) : F.Step S 0 := by
  constructor
  · intro y s _ _; simp
  · exact map_zero _
  · intro _; exact map_zero _
  · intro _; exact map_zero _
  · intro k _ _; exact map_zero _
  · intro k _ _ _; exact map_zero _

set_option maxHeartbeats 800000 in
theorem flex_of_joins (cl : F.Joins) (ex : ∃ x, F.Slice Q a m x) (i : Fin n) :
    F.Flex (F.Choices Q a m i) := by
  refine ⟨fun _ h => h.ok,F.choices_mean Q a m i,?_⟩
  intro d hd
  let w : Plan n := (fun j => if j=i then d else 0, 0)
  have fw : w.1 i = d := if_pos rfl
  have good : ∀ j, F.Step (F.Choices Q a m j) (w.1 j) := by
    intro j
    by_cases he : j=i
    · subst j; rw [fw]; exact hd
    · rw [show w.1 j = 0 from if_neg he]
      exact F.zero_step _
  obtain ⟨x,hx,t,ht,hnew⟩ := (F.sliceRule Q a m).move _ w ex (F.blends_slice Q a m)
    (fun v => (F.slice_iff Q a m v).mpr) (allowed cl rfl good)
  refine ⟨x.1 i,⟨x,hx,rfl⟩,t,ht,x+t • w,(F.slice_iff Q a m _).mp hnew,?_⟩
  rw [← date_apply, map_add,map_smul,date_apply,date_apply,fw]

end
end Lower.Frame
