import lower.Local
import lower.Rounds

/-!
A panel on three adjusted strikes. Every row includes its joint law and an
excess. Dates need not all quote all strikes: on an unused coordinate set
the interval to [0,ask on the initial stock]. There is no deletion of an
excess merely because its anchor happens to be absent in one assignment.
-/
namespace Lower
noncomputable section

structure Panel (n : ℕ) where
  q : Fin n → Quotes
  bid : ℝ
  ask : ℝ

abbrev Plan (n : ℕ) := (Fin n → Row) × ℝ
abbrev EndIx (n : ℕ) := Fin n × Bool

def date {n : ℕ} (i : Fin n) : Plan n →ₗ[ℝ] Row :=
  (LinearMap.proj i).comp (LinearMap.fst ℝ (Fin n → Row) ℝ)

def mean (n : ℕ) : Plan n →ₗ[ℝ] ℝ := LinearMap.snd ℝ _ _

namespace Frame
variable (F : Frame) {n : ℕ}

structure Base (Q : Panel n) (w : Plan n) : Prop where
  quote : ∀ i, F.Legal (Q.q i) (w.1 i)
  stock : Q.bid ≤ w.2 ∧ w.2 ≤ Q.ask
  common : ∀ i, F.Xc 0 (w.1 i) = w.2
  order : ∀ i j, i < j → ∀ k ∈ F.G, F.Xc k (w.1 i) ≤ F.Xc k (w.1 j)

def cut (b : Bool) : Fn := if b then tail else F.mass 0
def tag (b : Bool) : Fn := if b then F.mass F.H else F.mass F.g

def endpoint (e : EndIx n) : Plan n →ₗ[ℝ] ℝ := (F.cut e.2).comp (date e.1)
def anchor (e : EndIx n) : Plan n →ₗ[ℝ] ℝ := (F.tag e.2).comp (date e.1)

def stage (Q : Panel n) (a : ℕ) : Plan n → Prop :=
  Round.face (F.Base Q) F.endpoint F.anchor a

def deleted (Q : Panel n) (a : ℕ) : Set (EndIx n) :=
  Round.killed (F.Base Q) F.endpoint F.anchor a

def Slice (Q : Panel n) (a : ℕ) (m : ℝ) (w : Plan n) := F.stage Q a w ∧ w.2 = m
def Choices (Q : Panel n) (a : ℕ) (m : ℝ) (i : Fin n) (v : Row) :=
  ∃ w, F.Slice Q a m w ∧ w.1 i = v

theorem stage_iff (Q : Panel n) (a : ℕ) (w : Plan n) :
    F.stage Q a w ↔ F.Base Q w ∧ ∀ e ∈ F.deleted Q a, F.endpoint e w = 0 :=
  Round.face_iff _ _ _ _ _

theorem stage_zero (Q : Panel n) (w : Plan n) : F.stage Q 0 w ↔ F.Base Q w := Iff.rfl

theorem stage_succ (Q : Panel n) (a : ℕ) (w : Plan n) : F.stage Q (a+1) w ↔
    F.stage Q a w ∧ ∀ e : EndIx n, (∀ u, F.stage Q a u → F.anchor e u = 0) →
      F.endpoint e w = 0 := Iff.rfl

theorem endpoint_nonneg (Q : Panel n) (e : EndIx n) (w : Plan n)
    (h : F.Base Q w) : 0 ≤ F.endpoint e w := by
  change 0 ≤ F.cut e.2 (w.1 e.1)
  have hu := (h.quote e.1).1
  unfold cut
  split
  · exact hu.2.2
  · rw [F.m_eval]
    exact Finset.sum_nonneg fun s hs => hu.1 _ _ ⟨F.zero,hs⟩

section
variable {F} {Q : Panel n} {a : ℕ} {m : ℝ} {w u : Plan n}

theorem Slice.base (hw : F.Slice Q a m w) : F.Base Q w :=
  ((F.stage_iff Q a w).mp hw.1).1

theorem Slice.bound (hw : F.Slice Q a m w) (i : Fin n) :
    F.Xc 0 (w.1 i) = m := (hw.base.common i).trans hw.2

theorem Slice.keeps (hw : F.Slice Q a m w) (i : Fin n) (b : Bool)
    (h : (i,b) ∈ F.deleted Q a) : F.cut b (w.1 i) = 0 :=
  ((F.stage_iff Q a w).mp hw.1).2 (i,b) h

theorem Choices.ok {i : Fin n} {r : Row} (h : F.Choices Q a m i r) : F.OK r := by
  obtain ⟨z,hz,rfl⟩ := h
  exact (hz.base.quote i).1

theorem choices_mean (F : Frame) (Q : Panel n) (a : ℕ) (m : ℝ) (i : Fin n) :
    Fixed (F.Choices Q a m i) (F.Xc 0) := by
  rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
  exact (hv.bound i).trans (hw.bound i).symm

private theorem joins_keep (hw : F.Slice Q a m w) (hu : F.Slice Q a m u)
    {i : Fin n} {r : Row} (ok : F.OK r)
    (join : ∀ k ∈ F.G, F.Xc k r = max (F.Xc k (w.1 i)) (F.Xc k (u.1 i)))
    (b : Bool) (he : (i,b) ∈ F.deleted Q a) : F.cut b r = 0 := by
  have left := hw.keeps i b he
  have right := hu.keeps i b he
  cases b
  · simp only [cut,Bool.false_eq_true,if_false] at left right ⊢
    have eq := join F.g F.gInfo.1
    rw [F.first_formula ok,F.first_formula (hw.base.quote i).1,
      F.first_formula (hu.base.quote i).1,join 0 F.zero,hw.bound i,hu.bound i,
      left,right,max_self,max_self,zero_mul,add_zero,add_eq_left] at eq
    exact (mul_eq_zero.mp eq).resolve_right (ne_of_gt F.gInfo.2)
  · simp only [cut,if_true] at left right ⊢
    simpa only [F.high,left,right,max_self] using join F.H F.top

/-- Keep the first plan through i, take the maximum thereafter.
No adjacent calendar is lost at the junction. -/
theorem splice (cl : F.Joins) (hw : F.Slice Q a m w) (hu : F.Slice Q a m u) (i : Fin n) :
    ∃ v, F.Slice Q a m v ∧ v.1 i = w.1 i ∧
      ∀ j, i < j → ∀ k ∈ F.G, F.Xc k (u.1 j) ≤ F.Xc k (v.1 j) := by
  have rows : ∀ j, ∃ r, F.Legal (Q.q j) r ∧
      ∀ k ∈ F.G, F.Xc k r = max (F.Xc k (w.1 j)) (F.Xc k (u.1 j)) :=
    fun j => cl (Q.q j) _ _ (hw.base.quote j) (hu.base.quote j)
  choose r legal mx using rows
  let v : Plan n := (fun j => if i < j then r j else w.1 j, m)
  have early (j) (h : ¬ i < j) : v.1 j = w.1 j := if_neg h
  have late (j) (h : i < j) : v.1 j = r j := if_pos h
  refine ⟨v,⟨(F.stage_iff Q a v).mpr ⟨⟨?_,?_,?_,?_⟩,?_⟩,rfl⟩,early i (lt_irrefl _),?_⟩
  · intro j
    by_cases hj : i < j
    · rw [late j hj]; exact legal j
    · rw [early j hj]; exact hw.base.quote j
  · change Q.bid ≤ m ∧ m ≤ Q.ask
    exact hw.2 ▸ hw.base.stock
  · intro j
    by_cases hj : i < j
    · rw [late j hj,mx j 0 F.zero, hw.bound j, hu.bound j,max_self]
    · rw [early j hj,hw.bound j]
  · intro j l hjl k hk
    have ew := hw.base.order j l hjl k hk
    have eu := hu.base.order j l hjl k hk
    by_cases hj : i < j
    · rw [late j hj,late l (lt_trans hj hjl),mx j k hk,mx l k hk]
      exact max_le_max ew eu
    rw [early j hj]
    by_cases hl : i < l
    · rw [late l hl,mx l k hk]
      exact ew.trans (le_max_left _ _)
    · rw [early l hl]; exact ew
  · rintro ⟨j,b⟩ he
    change F.cut b (v.1 j) = 0
    by_cases hj : i < j
    · rw [late j hj]
      exact joins_keep hw hu (legal j).1 (mx j) b he
    · rw [early j hj]; exact hw.keeps j b he
  · intro j hj k hk
    rw [late j hj,mx j k hk]; exact le_max_right _ _

theorem calendar (cl : F.Joins) {i j : Fin n} (hij : i < j) {k : ℝ} (hk : k ∈ F.G)
    (he : ∀ w, F.Slice Q a m w → F.Xc k (w.1 i) = F.Xc k (w.1 j)) :
    Fixed (F.Choices Q a m i) (F.Xc k) ∧ Fixed (F.Choices Q a m j) (F.Xc k) := by
  have bound {x y} (hx : F.Slice Q a m x) (hy : F.Slice Q a m y) :
      F.Xc k (y.1 i) ≤ F.Xc k (x.1 i) := by
    obtain ⟨z,hz,eq,mx⟩ := splice cl hx hy i
    rw [he y hy,← eq,he z hz]
    exact mx j hij k hk
  constructor
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact le_antisymm (bound hy hx) (bound hx hy)
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    rw [← he x hx,← he y hy]
    exact le_antisymm (bound hy hx) (bound hx hy)
end
end Frame
end
end Lower
