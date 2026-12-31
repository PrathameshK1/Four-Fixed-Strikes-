import lower.Panel

/-! Represent the whole face as a finite intersection of half-spaces.
Lift a permissible single-date direction by zero on all other dates. -/
namespace Lower
noncomputable section

namespace Rule
variable {Z : Type} [AddCommGroup Z] [Module ℝ Z]

def between (f : Z →ₗ[ℝ] ℝ) (l u : ℝ) : Rule Z := (ge f l).both (le f u)

lemma between_move {f : Z →ₗ[ℝ] ℝ} {l u : ℝ} {S : Z → Prop} {d : Z}
    (safe : Fixed S f → f d = 0) : (between f l u).along S d := by
  constructor
  · intro h
    exact le_of_eq (safe (fun x y hx hy => (h x hx).trans (h y hy).symm)).symm
  · intro h
    exact le_of_eq (safe (fun x y hx hy => (h x hx).trans (h y hy).symm))

def every {ι : Type} [Fintype ι] (p : ι → Rule Z) : Rule Z :=
  each Finset.univ p

@[simp] lemma ok_every {ι : Type} [Fintype ι] (p : ι → Rule Z) (x : Z) :
    (every p).ok x ↔ ∀ i, (p i).ok x := by simp [every,each]

lemma slope_every {ι : Type} [Fintype ι] (p : ι → Rule Z) (S d) :
    (every p).along S d ↔ ∀ i, (p i).along S d := by simp [every,each]

end Rule

namespace Frame

variable (F : Frame) {n : ℕ}

lemma date_apply (i : Fin n) (w : Plan n) : date i w = w.1 i := rfl
lemma mean_apply (w : Plan n) : mean n w = w.2 := rfl

def localRule (Q : Panel n) (i : Fin n) : Rule (Plan n) :=
  let q := Q.q i
  let j := date i
  let price := fun k => (F.P k).comp j
  let cells := Rule.each F.G fun y => Rule.each (F.M y) fun s => Rule.ge ((cell y s).comp j) 0
  let ok := cells.both ((Rule.eq (F.total.comp j) 1).both (Rule.ge (tail.comp j) 0))
  let a := Rule.between (price F.A) q.bidA q.askA
  let b := Rule.between (price F.B) q.bidB q.askB
  let c' := Rule.between (price F.C) q.bidC q.askC
  ok.both (a.both (b.both c'))

lemma local_iff (Q : Panel n) (i : Fin n) (w : Plan n) :
    (F.localRule Q i).ok w ↔ F.Legal (Q.q i) (w.1 i) := by
  have key : (∀ y ∈ F.G, ∀ s ∈ F.M y, 0 ≤ cell y s (w.1 i)) ↔
      (∀ y s, F.Valid y s → 0 ≤ cell y s (w.1 i)) :=
    ⟨fun p y s h => p y h.1 s h.2, fun p y hy s hs => p y s ⟨hy,hs⟩⟩
  simp only [localRule,Rule.both,Rule.between,Rule.ge,Rule.le,Rule.eq,Rule.each,
    LinearMap.comp_apply,date_apply,Legal,OK,InBox,key]

def after (i : Fin n) := Finset.univ.filter (i < ·)

def calRule (i j : Fin n) : Rule (Plan n) :=
  Rule.each F.G fun k => Rule.ge ((F.Xc k).comp (date j) - (F.Xc k).comp (date i)) 0

def checks (Q : Panel n) : Rule (Plan n) :=
  let localR := Rule.every (F.localRule Q)
  let stock := Rule.between (mean n) Q.bid Q.ask
  let common := Rule.every fun i => Rule.eq ((F.Xc 0).comp (date i) - mean n) 0
  let cal := Rule.every fun i => Rule.each (after i) fun j => F.calRule i j
  localR.both (stock.both (common.both cal))

lemma checks_iff (Q : Panel n) (w : Plan n) : (F.checks Q).ok w ↔ F.Base Q w := by
  simp only [checks,Rule.both,Rule.ok_every,F.local_iff,Rule.between,Rule.ge,Rule.le,Rule.eq,
    calRule,Rule.each,LinearMap.sub_apply,LinearMap.comp_apply,date_apply,mean_apply,sub_nonneg,
    sub_eq_zero,after,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨l,h,m,c'⟩; exact ⟨l,h,m,c'⟩
  · intro b; exact ⟨b.quote,b.stock,b.common,b.order⟩

theorem blends_base (Q : Panel n) : Blends (F.Base Q) := by
  rw [← show (F.checks Q).ok = F.Base Q from funext fun w => propext (F.checks_iff Q w)]
  exact (F.checks Q).mix

open Classical in
def flags (Q : Panel n) (a : ℕ) : Finset (EndIx n) :=
  Finset.univ.filter (· ∈ F.deleted Q a)

lemma flagged (Q : Panel n) (a : ℕ) (e : EndIx n) :
    e ∈ F.flags Q a ↔ e ∈ F.deleted Q a := by simp [flags]

def sliceRule (Q : Panel n) (a : ℕ) (m : ℝ) : Rule (Plan n) :=
  ((F.checks Q).both (Rule.each (F.flags Q a) (fun e => Rule.eq (F.endpoint e) 0))).both
    (Rule.eq (mean n) m)

lemma slice_iff (Q : Panel n) (a : ℕ) (m : ℝ) (w : Plan n) :
    (F.sliceRule Q a m).ok w ↔ F.Slice Q a m w := by
  simp only [sliceRule,Rule.both,Rule.each,Rule.eq,F.checks_iff,F.flagged,Slice,F.stage_iff]
  rfl

theorem blends_slice (Q : Panel n) (a : ℕ) (m : ℝ) : Blends (F.Slice Q a m) := by
  rw [← show (F.sliceRule Q a m).ok = F.Slice Q a m from
    funext fun w => propext (F.slice_iff Q a m w)]
  exact (F.sliceRule Q a m).mix

end Frame
end
end Lower
