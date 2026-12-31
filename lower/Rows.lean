import lower.Direction
import Mathlib.Data.Finset.Max

/-! Elementary cells of a dated shadow/settlement law. The linear
functionals below are defined on signed rows so they also apply to local
perturbations of a feasible assignment. -/
namespace Lower
noncomputable section

structure Frame where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  hA : 0 ≤ A
  AB : A < B
  BC : B < C
  hD : 0 < D

abbrev Row := Joint × ℝ
abbrev Fn := Row →ₗ[ℝ] ℝ

def cell (y s : ℝ) : Fn := (LinearMap.proj s).comp
  ((LinearMap.proj y).comp (LinearMap.fst ℝ Joint ℝ))

def tail : Fn := LinearMap.snd ℝ Joint ℝ

def atom (y s : ℝ) : Row :=
  (fun u v => if u = y then if v = s then 1 else 0 else 0, 0)

def ray : Row := (0,1)

@[simp] lemma cell_atom (y s u v : ℝ) : cell u v (atom y s) =
    if u = y then if v = s then 1 else 0 else 0 := rfl
@[simp] lemma cell_ray (u v : ℝ) : cell u v ray = 0 := rfl
@[simp] lemma tail_atom (y s : ℝ) : tail (atom y s) = 0 := rfl
@[simp] lemma tail_ray : tail ray = 1 := rfl

def Fixed {Z : Type} (S : Z → Prop) (f : Z → ℝ) : Prop :=
  ∀ x y, S x → S y → f x = f y

namespace Frame
variable (F : Frame)

def G := nodes F.A F.B F.C F.D
def H := F.C+F.D
def M := marks F.G F.D
def Valid (y s : ℝ) := y ∈ F.G ∧ s ∈ F.M y

lemma posC : 0 < F.C := lt_trans (lt_of_le_of_lt F.hA F.AB) F.BC
lemma DH : F.D < F.H := lt_add_of_pos_left _ F.posC
lemma CH : F.C < F.H := lt_add_of_pos_right _ F.hD
lemma zero : (0:ℝ) ∈ F.G := by simp [G,Grid]
lemma memA : F.A ∈ F.G := by simp [G,Grid]
lemma memB : F.B ∈ F.G := by simp [G,Grid]
lemma memC : F.C ∈ F.G := by simp [G,Grid]
lemma memD : F.D ∈ F.G := by simp [G,Grid]
lemma top : F.H ∈ F.G := by simp [G,Grid,H]

lemma limits {y : ℝ} (hy : y ∈ F.G) : 0 ≤ y ∧ y ≤ F.H := by
  have ha := F.hA
  have hb := F.AB
  have hc := F.BC
  have hd := F.hD
  unfold H
  rcases in_nodes.mp hy with h|h|h|h|h|h|h|h <;> constructor <;> linarith

def nonzero : Finset ℝ := F.G.filter (0 < ·)

lemma hasPos : F.nonzero.Nonempty := ⟨_,Finset.mem_filter.mpr ⟨F.memD,F.hD⟩⟩

def g := F.nonzero.min' F.hasPos

lemma gInfo : F.g ∈ F.G ∧ 0 < F.g := Finset.mem_filter.mp (Finset.min'_mem _ F.hasPos)

lemma first {y : ℝ} (hy : y ∈ F.G) (h : 0 < y) : F.g ≤ y :=
  Finset.min'_le _ y (Finset.mem_filter.mpr ⟨hy,h⟩)

lemma gD : F.g ≤ F.D := F.first F.memD F.hD
lemma gH : F.g < F.H := lt_of_le_of_lt F.gD F.DH

lemma valid_iff {y s : ℝ} : F.Valid y s ↔ y ∈ F.G ∧
    (s ∈ F.G ∨ s ∈ F.G.image (c F.D)) ∧ (y-F.D ≤ s ∧ 0 ≤ s) ∧ s ≤ y := by
  simp [Valid,M,marks,c,max_le_iff]

lemma pure {y : ℝ} (hy : y ∈ F.G) : F.Valid y y :=
  F.valid_iff.mpr ⟨hy,Or.inl hy,⟨sub_le_self _ F.hD.le,(F.limits hy).1⟩,le_rfl⟩

lemma low : F.Valid F.g 0 :=
  F.valid_iff.mpr ⟨F.gInfo.1,Or.inl F.zero,⟨sub_nonpos.mpr F.gD,le_rfl⟩,F.gInfo.2.le⟩

def mass (y : ℝ) : Fn := ∑ s ∈ F.M y, cell y s
def total : Fn := ∑ y ∈ F.G, F.mass y
def Xc (k : ℝ) : Fn := (∑ y ∈ F.G, c k y • F.mass y) + tail
def P (k : ℝ) : Fn := (∑ y ∈ F.G, ∑ s ∈ F.M y, c k s • cell y s) + tail

lemma m_eval (u : Row) (y : ℝ) : F.mass y u = ∑ s ∈ F.M y, cell y s u := by
  simp [mass,LinearMap.sum_apply]
lemma tot_eval (u : Row) : F.total u = ∑ y ∈ F.G, F.mass y u := by
  simp [total,LinearMap.sum_apply]
lemma x_eval (u : Row) (k : ℝ) : F.Xc k u = (∑ y ∈ F.G, F.mass y u * c k y) + tail u := by
  simp [Xc,LinearMap.sum_apply,mul_comm]
lemma p_eval (u : Row) (k : ℝ) :
    F.P k u = (∑ y ∈ F.G, ∑ s ∈ F.M y, cell y s u * c k s) + tail u := by
  simp [P,LinearMap.sum_apply,mul_comm]

lemma m_atom {y s : ℝ} (v : F.Valid y s) (z : ℝ) :
    F.mass z (atom y s) = if z=y then 1 else 0 := by
  by_cases h : z=y
  · subst z
    simp [F.m_eval,v.2]
  · simp [F.m_eval,h]

lemma tot_atom {y s : ℝ} (v : F.Valid y s) : F.total (atom y s) = 1 := by
  simp [F.tot_eval,F.m_atom v,v.1]

lemma x_atom {y s : ℝ} (v : F.Valid y s) (k : ℝ) : F.Xc k (atom y s) = c k y := by
  simp [F.x_eval,F.m_atom v,v.1,ite_mul]

lemma p_atom {y s : ℝ} (v : F.Valid y s) (k : ℝ) : F.P k (atom y s) = c k s := by
  rw [F.p_eval,Finset.sum_eq_single_of_mem y v.1]
  · simp [v.2,ite_mul]
  · intro z _ hz
    simp [hz]

@[simp] lemma m_ray (z : ℝ) : F.mass z ray = 0 := by simp [F.m_eval]
@[simp] lemma tot_ray : F.total ray = 0 := by simp [F.tot_eval]
@[simp] lemma x_ray (k : ℝ) : F.Xc k ray = 1 := by simp [F.x_eval]
@[simp] lemma p_ray (k : ℝ) : F.P k ray = 1 := by simp [F.p_eval]

def OK (u : Row) : Prop :=
  (∀ y s, F.Valid y s → 0 ≤ cell y s u) ∧ F.total u = 1 ∧ 0 ≤ tail u

def Occurs (S : Row → Prop) (y s : ℝ) : Prop :=
  F.Valid y s ∧ ∃ u, S u ∧ 0 < cell y s u

def Seen (S : Row → Prop) (y : ℝ) : Prop := ∃ s, F.Occurs S y s

/-- Only universally tight constraints can obstruct a sufficiently small move.
Requiring equality on constant price coordinates is deliberately conservative. -/
structure Step (S : Row → Prop) (d : Row) : Prop where
  cells : ∀ y s, F.Valid y s → ¬ F.Occurs S y s → 0 ≤ cell y s d
  norm : F.total d = 0
  at0 : Fixed S (F.mass 0) → F.mass 0 d = 0
  endR : Fixed S tail → tail d = 0
  cal : ∀ k ∈ F.G, Fixed S (F.Xc k) → F.Xc k d = 0
  quote : ∀ k ∈ F.G, k ≤ F.C → Fixed S (F.P k) → F.P k d = 0

structure Flex (S : Row → Prop) : Prop where
  ok : ∀ u, S u → F.OK u
  mean : Fixed S (F.Xc 0)
  move : ∀ d, F.Step S d → ∃ u, S u ∧ ∃ t : ℝ, 0 < t ∧ S (u + t • d)

end Frame
end
end Lower
