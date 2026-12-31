import lower.Direction

/-!
# Stabilization of successive restrictions

On a convex region, a linear functional constant on each mean slice is affine
in the mean. Two distinct means where it vanishes force it to vanish throughout
the region. Hence a proper first restriction fixes the mean of every survivor.
Once the mean is fixed, each restriction either keeps the whole region or
leaves it empty.
-/

namespace Lower.Round
noncomputable section

variable {Z : Type} [AddCommGroup Z] [Module ℝ Z] {ι : Type*}

private def step (f g : ι → Z →ₗ[ℝ] ℝ) (S : Z → Prop) (x : Z) : Prop :=
  S x ∧ ∀ i, (∀ y, S y → g i y = 0) → f i x = 0

def face (B : Z → Prop) (f g : ι → Z →ₗ[ℝ] ℝ) : ℕ → Z → Prop
  | 0 => B
  | n+1 => step f g (face B f g n)

@[simp] theorem face_zero (B : Z → Prop) (f g : ι → Z →ₗ[ℝ] ℝ) : face B f g 0 = B := rfl

theorem face_succ (B : Z → Prop) (f g : ι → Z →ₗ[ℝ] ℝ) (n : ℕ) (x : Z) :
    face B f g (n+1) x ↔
      face B f g n x ∧ ∀ i, (∀ y, face B f g n y → g i y = 0) → f i x = 0 := Iff.rfl

/-- Indices whose first vanishing test has already occurred before round n. -/
def killed (B : Z → Prop) (f g : ι → Z →ₗ[ℝ] ℝ) (n : ℕ) : Set ι :=
  {i | ∃ m < n, ∀ y, face B f g m y → g i y = 0}

theorem face_iff (B : Z → Prop) (f g : ι → Z →ₗ[ℝ] ℝ) (n : ℕ) (x : Z) :
    face B f g n x ↔ B x ∧ ∀ i ∈ killed B f g n, f i x = 0 := by
  induction n with
  | zero => simp [killed]
  | succ n ih =>
    rw [face_succ]
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨hb, hs⟩ := ih.mp hx
      refine ⟨hb, ?_⟩
      rintro i ⟨m, hm, hg⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with h | h
      · exact hs i ⟨m, h, hg⟩
      · subst m
        exact hn i hg
    · rintro ⟨hb, hs⟩
      refine ⟨ih.mpr ⟨hb, ?_⟩, fun i h => hs i ⟨n, Nat.lt_succ_self _, h⟩⟩
      rintro i ⟨m, hm, hg⟩
      exact hs i ⟨m, Nat.lt_succ_of_lt hm, hg⟩

def Slices (B : Z → Prop) (M : Z →ₗ[ℝ] ℝ) (f g : ι → Z →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∀ i, (∀ y, face B f g n y → g i y = 0) →
    ∀ x y, face B f g n x → face B f g n y → M x = M y → f i x = f i y

variable {B : Z → Prop} {M : Z →ₗ[ℝ] ℝ} {f g : ι → Z →ₗ[ℝ] ℝ}

theorem base {n : ℕ} {x : Z} (hx : face B f g n x) : B x := ((face_iff B f g n x).mp hx).1

theorem blends (mix : Blends B) (f g : ι → Z →ₗ[ℝ] ℝ) (n : ℕ) : Blends (face B f g n) := by
  intro x y a b hx hy ha hb hab
  obtain ⟨bx, zx⟩ := (face_iff B f g n x).mp hx
  obtain ⟨by', zy⟩ := (face_iff B f g n y).mp hy
  apply (face_iff B f g n _).mpr
  refine ⟨mix bx by' ha hb hab, ?_⟩
  intro i hi
  simp [map_add, map_smul, zx i hi, zy i hi]

private theorem secant (mix : Blends B) {L : Z →ₗ[ℝ] ℝ}
    (sl : ∀ x y, B x → B y → M x = M y → L x = L y)
    {x y z : Z} (hx : B x) (hy : B y) (hz : B z)
    (hxy : M x < M y) (hxz : M x ≤ M z) (hzy : M z ≤ M y) :
    (M y - M x) * L z = (M y - M z) * L x + (M z - M x) * L y := by
  let a := (M y - M z) / (M y - M x)
  let b := (M z - M x) / (M y - M x)
  have hd := sub_pos.mpr hxy
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hzy) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxz) hd.le
  have ea : a * (M y - M x) = M y - M z := div_mul_cancel₀ _ hd.ne'
  have eb : b * (M y - M x) = M z - M x := div_mul_cancel₀ _ hd.ne'
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, div_eq_iff hd.ne']
    ring
  have eq : M (a • x + b • y) = M z := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith only [ea, congrArg (fun t => t * M y) hab]
  have h := sl _ _ (mix hx hy ha hb hab) hz eq
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [← h, ← ea, ← eb]
  ring

private theorem zero_of_pair (mix : Blends B) {L : Z →ₗ[ℝ] ℝ}
    (sl : ∀ x y, B x → B y → M x = M y → L x = L y)
    {x y : Z} (hx : B x) (hy : B y) (hxy : M x < M y)
    (zx : L x = 0) (zy : L y = 0) (z : Z) (hz : B z) : L z = 0 := by
  apply (mul_eq_zero.mp (show (M y - M x) * L z = 0 from ?_)).resolve_left (sub_pos.mpr hxy).ne'
  rcases le_total (M z) (M x) with h | h
  · have t := secant mix sl hz hy hx (h.trans_lt hxy) h hxy.le
    simpa [zx, zy] using t.symm
  rcases le_total (M z) (M y) with k | k
  · simpa [zx, zy] using secant mix sl hx hy hz hxy h k
  · have t := secant mix sl hx hz hy (hxy.trans_le k) hxy.le k
    simpa [zx, zy] using t.symm

private theorem fixed_of_change (mix : Blends B) (s0 : Slices B M f g 0)
    (changed : face B f g 1 ≠ face B f g 0) :
    ∀ x y, face B f g 1 x → face B f g 1 y → M x = M y := by
  intro x y hx hy
  by_contra h
  apply changed
  funext z
  apply propext
  refine ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩
  intro i hg
  rcases lt_or_gt_of_ne h with hxy | hyx
  · exact zero_of_pair mix (s0 i hg) hx.1 hy.1 hxy (hx.2 i hg) (hy.2 i hg) z hz
  · exact zero_of_pair mix (s0 i hg) hy.1 hx.1 hyx (hy.2 i hg) (hx.2 i hg) z hz

private theorem fixed_step {n : ℕ}
    (fixed : ∀ x y, face B f g n x → face B f g n y → M x = M y)
    (sl : Slices B M f g n) : face B f g (n+2) = face B f g (n+1) := by
  by_cases h : ∃ x, face B f g (n+1) x
  · obtain ⟨x, hx⟩ := h
    have eq : face B f g (n+1) = face B f g n := by
      funext y
      apply propext
      refine ⟨fun hy => hy.1, fun hy => ⟨hy, ?_⟩⟩
      intro i hg
      exact (sl i hg y x hy hx.1 (fixed y x hy hx.1)).trans (hx.2 i hg)
    exact congrArg (step f g) eq
  · funext x
    exact propext ⟨fun hx => hx.1, fun hx => (h ⟨x, hx⟩).elim⟩

private theorem stable {m : ℕ} (eq : face B f g (m+1) = face B f g m) (n : ℕ) :
    face B f g (n+m) = face B f g m := by
  induction n with
  | zero => rw [zero_add]
  | succ n ih =>
    rw [Nat.succ_add]
    exact (congrArg (step f g) ih).trans eq

theorem stable_one (fixed : ∀ x y, B x → B y → M x = M y) (s0 : Slices B M f g 0)
    (n : ℕ) : face B f g (n+1) = face B f g 1 :=
  stable (fixed_step fixed s0) n

theorem stable_two (mix : Blends B) (_nn : ∀ i x, B x → 0 ≤ f i x)
    (s0 : Slices B M f g 0) (s1 : Slices B M f g 1)
    (n : ℕ) : face B f g (n+2) = face B f g 2 := by
  apply stable
  by_cases h : face B f g 1 = face B f g 0
  · exact congrArg (step f g) (congrArg (step f g) h)
  · exact fixed_step (fixed_of_change mix s0 h) s1

theorem empty_one (fixed : ∀ x y, B x → B y → M x = M y) (s0 : Slices B M f g 0)
    (n : ℕ) (hn : ¬∃ x, face B f g n x) : ¬∃ x, face B f g 1 x := by
  rintro ⟨x, hx⟩
  have h : face B f g (n+1) x := (stable_one fixed s0 n).symm ▸ hx
  exact hn ⟨x, h.1⟩

theorem empty_two (mix : Blends B) (nn : ∀ i x, B x → 0 ≤ f i x)
    (s0 : Slices B M f g 0) (s1 : Slices B M f g 1)
    (n : ℕ) (hn : ¬∃ x, face B f g n x) : ¬∃ x, face B f g 2 x := by
  rintro ⟨x, hx⟩
  have h : face B f g (n+2) x := (stable_two mix nn s0 s1 n).symm ▸ hx
  exact hn ⟨x, h.1.1⟩

end
end Lower.Round
