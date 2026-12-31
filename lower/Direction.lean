import lower.Laws
import Mathlib.Analysis.Convex.Basic

/-!
A one-sided relative-interior argument without choosing an interior point.
For any nonempty convex set of feasible points, a direction complying with
the inequalities tight throughout that set can be taken for a positive
distance starting from *some* member. Finite intersections suffice.
-/
namespace Lower
noncomputable section

def Blends {Z : Type} [AddCommGroup Z] [Module ℝ Z] (p : Z → Prop) : Prop :=
  ∀ {x y : Z} {a b : ℝ}, p x → p y → 0 ≤ a → 0 ≤ b → a+b = 1 → p (a • x + b • y)

structure Rule (Z : Type) [AddCommGroup Z] [Module ℝ Z] where
  ok : Z → Prop
  along : (Z → Prop) → Z → Prop
  mix : Blends ok
  move : ∀ (S : Z → Prop) (d : Z), (∃ x, S x) → Blends S →
    (∀ x, S x → ok x) → along S d →
    ∃ x, S x ∧ ∃ t : ℝ, 0 < t ∧ ok (x + t • d)

namespace Rule
variable {Z : Type} [AddCommGroup Z] [Module ℝ Z]

def ge (f : Z →ₗ[ℝ] ℝ) (b : ℝ) : Rule Z where
  ok x := b ≤ f x
  along S d := (∀ x, S x → f x = b) → 0 ≤ f d
  mix := by
    intro x y a e hx hy ha he h
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      b = a*b+e*b := by rw [← add_mul,h,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy he)
  move := by
    intro S d hS _ sub step
    by_cases hd : 0 ≤ f d
    · obtain ⟨x,hx⟩ := hS
      refine ⟨x,hx,1,one_pos,?_⟩
      rw [one_smul,map_add]
      exact le_add_of_le_of_nonneg (sub x hx) hd
    push_neg at hd
    have hn : ¬∀ x, S x → f x = b := fun h => (not_le.mpr hd) (step h)
    push_neg at hn
    obtain ⟨x,hx,hnx⟩ := hn
    have hb := lt_of_le_of_ne (sub x hx) (Ne.symm hnx)
    refine ⟨x,hx,(f x-b)/(-f d),div_pos (by linarith) (by linarith),?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    have hn0 : f d ≠ 0 := ne_of_lt hd
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hn0]
    linarith

def le (f : Z →ₗ[ℝ] ℝ) (b : ℝ) : Rule Z where
  ok x := f x ≤ b
  along S d := (∀ x, S x → f x = b) → f d ≤ 0
  mix := by
    intro x y a e hx hy ha he h
    simp only [map_add, map_smul, smul_eq_mul]
    calc
      _ ≤ a*b+e*b := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy he)
      _ = b := by rw [← add_mul,h,one_mul]
  move := by
    intro S d hS mix sub step
    have hd := (ge (-f) (-b)).move S d hS mix (fun x hx => neg_le_neg (sub x hx))
      (fun ht => neg_nonneg.mpr (step (fun x hx => neg_injective (ht x hx))))
    simpa only [ge,LinearMap.neg_apply,neg_le_neg_iff] using hd

def eq (f : Z →ₗ[ℝ] ℝ) (b : ℝ) : Rule Z where
  ok x := f x = b
  along _ d := f d = 0
  mix := by
    intro x y a e hx hy _ _ h
    rw [map_add,map_smul,map_smul,hx,hy,smul_eq_mul,smul_eq_mul,← add_mul,h,one_mul]
  move := by
    rintro S d ⟨x,hx⟩ _ sub step
    refine ⟨x,hx,1,one_pos,?_⟩
    rw [one_smul,map_add,sub x hx,step,add_zero]

def both (p q : Rule Z) : Rule Z where
  ok x := p.ok x ∧ q.ok x
  along S d := p.along S d ∧ q.along S d
  mix := by
    rintro x y a b ⟨xp,xq⟩ ⟨yp,yq⟩ ha hb h
    exact ⟨p.mix xp yp ha hb h,q.mix xq yq ha hb h⟩
  move := by
    rintro S d hS mix sub ⟨dp,dq⟩
    obtain ⟨x,hx,a,ha,hax⟩ := p.move S d hS mix (fun t ht => (sub t ht).1) dp
    obtain ⟨y,hy,b,hb,hby⟩ := q.move S d hS mix (fun t ht => (sub t ht).2) dq
    let u := b / (a+b)
    let v := a / (a+b)
    have pos : 0 < a+b := by linarith
    have hu : 0 < u := div_pos hb pos
    have hv : 0 < v := div_pos ha pos
    have huv : u+v = 1 := by unfold u v; field_simp; ring
    refine ⟨u • x + v • y, mix hx hy hu.le hv.le huv, u*a, mul_pos hu ha,?_,?_⟩
    · simpa only [smul_add,smul_smul,add_assoc,add_left_comm,add_comm]
        using p.mix hax (sub y hy).1 hu.le hv.le huv
    · rw [show u*a = v*b by unfold u v; ring]
      simpa only [smul_add,smul_smul,add_assoc]
        using q.mix (sub x hx).2 hby hu.le hv.le huv

def always (Z : Type) [AddCommGroup Z] [Module ℝ Z] : Rule Z where
  ok _ := True
  along _ _ := True
  mix := by intro x y a b _ _ _ _ _; trivial
  move := by rintro S d ⟨x,hx⟩ _ _ _; exact ⟨x,hx,1,one_pos,trivial⟩

def each {ι : Type} (I : Finset ι) (p : ι → Rule Z) : Rule Z where
  ok x := ∀ i ∈ I, (p i).ok x
  along S d := ∀ i ∈ I, (p i).along S d
  mix := by
    intro x y a b hx hy ha hb h i hi
    exact (p i).mix (hx i hi) (hy i hi) ha hb h
  move := by
    classical
    intro S d hS mix
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hS
      exact fun _ _ => ⟨x,hx,1,one_pos,by simp⟩
    | @insert i I _ ih =>
      intro sub step
      have subsat : ∀ x, S x → (p i).ok x := fun x h => sub x h i (Finset.mem_insert_self ..)
      have subtr : ∀ x, S x → ∀ j ∈ I, (p j).ok x :=
        fun x h j hj => sub x h j (Finset.mem_insert_of_mem hj)
      obtain ⟨x,hx,a,ha,hax⟩ := (p i).move S d hS mix subsat (step i (Finset.mem_insert_self ..))
      obtain ⟨y,hy,b,hb,hby⟩ := ih subtr (fun j hj => step j (Finset.mem_insert_of_mem hj))
      let u := b / (a+b)
      let v := a / (a+b)
      have pos : 0 < a+b := by linarith
      have hu : 0 < u := div_pos hb pos
      have hv : 0 < v := div_pos ha pos
      have huv : u+v = 1 := by unfold u v; field_simp; ring
      refine ⟨u • x + v • y, mix hx hy hu.le hv.le huv, u*a, mul_pos hu ha,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [smul_add,smul_smul,add_assoc,add_left_comm,add_comm]
          using (p j).mix hax (subsat y hy) hu.le hv.le huv
      · rw [show u*a = v*b by unfold u v; ring]
        simpa only [smul_add,smul_smul,add_assoc]
          using (p j).mix (subtr x hx j hj) (hby j hj) hu.le hv.le huv

end Rule
end
end Lower
