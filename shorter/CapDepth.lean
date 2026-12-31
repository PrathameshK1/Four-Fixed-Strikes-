import shorter.CapLive

/-! Sharp dependence on the height of the additional finite shadow node. -/
namespace Shorter.Capped
noncomputable section

variable {h : ℝ} {n j : ℕ}

def depth (n : ℕ) (h : ℝ) : ℕ :=
  if h < threshold n then 0 else if h = threshold n then n-1 else n

lemma room (hh : 0 < h) (ht : threshold n < h) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ k, sufficient h n a k := by
  have hs := (div_lt_iff₀ (by positivity : (0:ℝ) < 1280*n+64)).mp ht
  let a := min 1 ((h*(1280*n+64)-6400*n)/h)
  have ha : 0 < a := lt_min one_pos (div_pos (sub_pos.mpr hs) hh)
  refine ⟨a,ha,min_le_left _ _,?_⟩
  intro k
  have zv : z a k 0 ≤ a := by rw [z,if_pos rfl]; split <;> linarith
  have e := (le_div_iff₀ hh).mp (zv.trans (min_le_right _ _))
  unfold sufficient
  linarith only [e]

theorem cutoff (hh : 0 < h) (hn : 2 ≤ n) (j : ℕ) :
    (∃ v, stage h n j v) ↔ j < depth n h := by
  unfold depth
  split
  · rename_i ht
    exact ⟨by rintro ⟨v,hv⟩; exact False.elim ((not_le.mpr ht) (need hh hn (initial hv))),
      by omega⟩
  rename_i ht
  split
  · rename_i he
    constructor
    · rintro ⟨v,hv⟩
      apply lt_of_not_ge
      intro he'
      exact early hh hn he.le ⟨v,restrict_stage hv he'⟩
    · intro ge
      have link (k : ℕ) (hk : 1 ≤ k) : sufficient h n 1 k := by
        have s := (div_le_iff₀ (by positivity : (0:ℝ)<1280*n+64)).mp he.ge
        simpa [sufficient,z,show 0 < k by omega] using s
      exact ⟨_,survive hh hn one_pos le_rfl 1 link j (1+j) le_rfl (by omega)⟩
  · rename_i e
    refine ⟨fun ⟨_,hv⟩ => upper hn hv,?_⟩
    intro hj
    obtain ⟨a,ha,hu,hl⟩ := room hh (lt_of_le_of_ne (not_lt.mp ht) (Ne.symm e))
    exact ⟨_,survive hh hn ha hu 0 (fun k _ => hl k) j j (by omega) hj⟩

theorem threshold_formula (n : ℕ) :
    27 + threshold n = 32 - 5/(20*(n:ℝ)+1) := by
  unfold threshold
  have : (0:ℝ) < 1280*n+64 := by positivity
  have : (0:ℝ) < 20*n+1 := by positivity
  field_simp
  ring

/-- Point 32 works simultaneously for every depth parameter n. -/
theorem bound32 (hn : 2 ≤ n) (j : ℕ) :
    (∃ v, stage 5 n j v) ↔ j < n := by
  have t : threshold n < 5 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < 1280*n+64)).mpr
    linarith
  simpa only [depth,if_neg (not_lt.mpr t.le),if_neg (ne_of_gt t)] using
    (cutoff (h:=5) (by norm_num) hn j)

/-- Every strictly smaller common height eventually fails even the
initial closed test. -/
theorem sharp (hh : 0 < h) (lt : h < 5) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ ∃ v, stage h n 0 v := by
  have a : 0 < 5 - h := sub_pos.mpr lt
  obtain ⟨k,hk⟩ := exists_nat_gt (5/(5-h))
  refine ⟨k+2,?_⟩
  intro m hm
  have hu : (k:ℝ) < m := by exact_mod_cast (show k < m by omega)
  have g : 5/(20*(m:ℝ)+1) < 5-h := by
    rw [div_lt_iff₀ (by positivity)]
    have hr : 5 < (20*(m:ℝ)+1)*(5-h) :=
      (div_lt_iff₀ a).mp (show 5/(5-h) < 20*(m:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) m])
    linarith only [hr]
  have t : h < threshold m := by linarith only [g,threshold_formula m]
  rintro ⟨v,hv⟩
  exact (not_le.mpr t) (need hh (by omega) hv)

#print axioms cutoff
#print axioms bound32
#print axioms sharp
end
end Shorter.Capped
