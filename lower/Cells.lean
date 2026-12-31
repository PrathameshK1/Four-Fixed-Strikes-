import lower.Rows

/-! A cell need only be occupied in *some* feasible point of the slice to
supply a negative coefficient. This permits simultaneous exchanges. -/
namespace Lower.Frame
noncomputable section
variable {F : Frame} {S : Row → Prop} {y s z t : ℝ} {u d : Row}

lemma cell_nonneg (y s a b : ℝ) : 0 ≤ cell y s (atom a b) := by
  rw [cell_atom]
  split_ifs <;> norm_num

lemma cell_erase (ha : F.Occurs S y s) (hb : ¬ F.Occurs S z t) :
    cell z t (atom y s) = 0 := by
  by_cases hz : z = y
  · subst z
    have hn : t ≠ s := fun h => hb (h.symm ▸ ha)
    simp [hn]
  · simp [hz]

namespace Flex
variable (h : F.Flex S)
include h

lemma nonneg (hu : S u) (hy : y ∈ F.G) : 0 ≤ F.mass y u := by
  rw [F.m_eval]
  exact Finset.sum_nonneg fun s hs => (h.ok u hu).1 y s ⟨hy,hs⟩

lemma blank (hu : S u) (hv : F.Valid y s) (hn : ¬ F.Occurs S y s) : cell y s u = 0 :=
  le_antisymm (le_of_not_gt fun hpos => hn ⟨hv,_,hu,hpos⟩) ((h.ok _ hu).1 _ _ hv)

lemma seen_iff (hy : y ∈ F.G) : F.Seen S y ↔ ∃ u, S u ∧ 0 < F.mass y u := by
  constructor
  · rintro ⟨s,⟨_,hs⟩,u,hu,hpos⟩
    refine ⟨u,hu,?_⟩
    rw [F.m_eval]
    exact lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun s => cell y s u) (fun a ha => (h.ok u hu).1 y a ⟨hy,ha⟩) hs)
  · rintro ⟨u,hu,hpos⟩
    by_contra hn
    rw [F.m_eval,Finset.sum_eq_zero (fun s hs => h.blank hu ⟨hy,hs⟩
      (fun ho => hn ⟨s,ho⟩))] at hpos
    exact lt_irrefl _ hpos

lemma missing (hu : S u) (hy : y ∈ F.G) (hn : ¬ F.Seen S y) : F.mass y u = 0 :=
  le_antisymm (le_of_not_gt fun hp => hn ((h.seen_iff hy).mpr ⟨_,hu,hp⟩)) (h.nonneg hu hy)

lemma fixed (hd : F.Step S d) (f : Fn) (hf : Fixed S f) : f d = 0 := by
  obtain ⟨x,hx,a,ha,hy⟩ := h.move d hd
  have e := hf _ _ hx hy
  rw [map_add,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp (show a * f d = 0 by linarith)).resolve_left (ne_of_gt ha)

lemma creates (hd : F.Step S d) (hv : F.Valid y s) (hp : 0 < cell y s d) :
    F.Occurs S y s := by
  by_contra hn
  have he := h.fixed hd (cell y s) (fun _ _ hu hv' =>
    (h.blank hu hv hn).trans (h.blank hv' hv hn).symm)
  exact (ne_of_gt hp) he

lemma swap (ha : F.Occurs S y s) (hb : F.Occurs S z t)
    (hc : F.Valid y t) (he : F.Valid z s) : F.Occurs S y t := by
  by_contra hn
  let δ := atom y t + atom z s - atom y s - atom z t
  have step : F.Step S δ := by
    constructor
    · intro i j _ no
      simp only [δ,map_sub,map_add,cell_erase ha no,cell_erase hb no,sub_zero]
      exact add_nonneg (cell_nonneg ..) (cell_nonneg ..)
    · simp only [δ,map_sub,map_add,F.tot_atom hc,F.tot_atom he,F.tot_atom ha.1,F.tot_atom hb.1]; ring
    · intro _
      simp only [δ,map_sub,map_add,F.m_atom hc,F.m_atom he,F.m_atom ha.1,F.m_atom hb.1]; ring
    · intro _; simp [δ]
    · intro k _ _
      simp only [δ,map_sub,map_add,F.x_atom hc,F.x_atom he,F.x_atom ha.1,F.x_atom hb.1]; ring
    · intro k _ _ _
      simp only [δ,map_sub,map_add,F.p_atom hc,F.p_atom he,F.p_atom ha.1,F.p_atom hb.1]; ring
  apply hn (h.creates step hc _)
  simp only [δ,map_sub,map_add,cell_erase ha hn,cell_erase hb hn,sub_zero]
  exact add_pos_of_pos_of_nonneg (by simp) (cell_nonneg ..)

end Flex
end
end Lower.Frame
