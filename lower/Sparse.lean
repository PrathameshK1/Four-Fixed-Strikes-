import lower.Final

/-!
# Quotes that are absent on some dates

Strikes are already adjusted for the underlying spread. The raw specification
mentions only actual quotes. For any finite set of at most three nonnegative
global strikes we can choose a frame. Absent quotes are then redundant on the
whole feasible set, so they change none of the simultaneous deletion rounds.
-/
namespace Lower
noncomputable section

/-- Choose three ordered coordinates including every actual strike. -/
theorem embed_three {D : ℝ} (hp : 0 < D) (K : Finset ℝ)
    (hk : K.card ≤ 3) (hn : ∀ k ∈ K, 0 ≤ k) :
    ∃ F : Frame, F.D = D ∧ ∀ k ∈ K, k = F.A ∨ k = F.B ∨ k = F.C := by
  by_cases he : K.Nonempty
  · obtain ⟨a,ha,amin⟩ := K.exists_min_image id he
    simp only [id] at amin
    have ha0 := hn a ha
    have lessa (k : ℝ) (h : k ∈ K.erase a) : a < k :=
      lt_of_le_of_ne (amin k (Finset.mem_erase.mp h).2) (Finset.mem_erase.mp h).1.symm
    by_cases hb : (K.erase a).Nonempty
    · obtain ⟨b,eb,bmin⟩ := (K.erase a).exists_min_image id hb
      simp only [id] at bmin
      have hab := lessa b eb
      have hc : ((K.erase a).erase b).card ≤ 1 := by
        rw [Finset.card_erase_of_mem eb,Finset.card_erase_of_mem ha]; omega
      by_cases hs : ((K.erase a).erase b).Nonempty
      · have hh := Finset.card_pos.mpr hs
        obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show ((K.erase a).erase b).card = 1 by omega)
        have ez : z ∈ (K.erase a).erase b := by simp [hz]
        have hbz := lt_of_le_of_ne (bmin z (Finset.mem_erase.mp ez).2)
          (Finset.mem_erase.mp ez).1.symm
        refine ⟨⟨a,b,z,D,ha0,hab,hbz,hp⟩,rfl,?_⟩
        intro k h
        change k = a ∨ k = b ∨ k = z
        by_cases u : k = a
        · exact Or.inl u
        by_cases v : k = b
        · exact Or.inr (Or.inl v)
        have t := Finset.mem_erase.mpr ⟨v,Finset.mem_erase.mpr ⟨u,h⟩⟩
        exact Or.inr (Or.inr (by simpa [hz] using t))
      · refine ⟨⟨a,b,b+1,D,ha0,hab,by linarith,hp⟩,rfl,?_⟩
        intro k h
        by_cases u : k = a
        · exact Or.inl u
        by_cases v : k = b
        · exact Or.inr (Or.inl v)
        exact (hs ⟨k,Finset.mem_erase.mpr ⟨v,Finset.mem_erase.mpr ⟨u,h⟩⟩⟩).elim
    · refine ⟨⟨a,a+1,a+2,D,ha0,by linarith,by linarith,hp⟩,rfl,?_⟩
      intro k h
      by_cases u : k = a
      · exact Or.inl u
      exact (hb ⟨k,Finset.mem_erase.mpr ⟨u,h⟩⟩).elim
  · exact ⟨⟨0,1,2,D,le_rfl,by norm_num,by norm_num,hp⟩,rfl,fun k h => (he ⟨k,h⟩).elim⟩

theorem Frame.price_bounds (F : Frame) {k : ℝ} (hk : 0 ≤ k) {x : Row} (hx : F.OK x) :
    0 ≤ F.P k x ∧ F.P k x ≤ F.Xc 0 x := by
  rw [F.p_eval,F.x_eval]
  constructor
  · apply add_nonneg _ hx.2.2
    refine Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun s hs => ?_
    exact mul_nonneg (hx.1 y s ⟨hy,hs⟩) (le_max_right _ _)
  · refine add_le_add (Finset.sum_le_sum ?_) le_rfl
    intro y hy
    rw [F.m_eval,Finset.sum_mul]
    refine Finset.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left ?_ (hx.1 y s ⟨hy,hs⟩))
    have t := (F.valid_iff.mp ⟨hy, hs⟩).2.2.2
    unfold c
    exact max_le_max (by linarith) le_rfl

structure Interval where
  bid : ℝ
  ask : ℝ
  sane : bid ≤ ask

structure Sparse (n : ℕ) where
  stock : Interval
  quote : Fin n → ℝ → Option Interval

namespace Sparse
variable {n : ℕ} (Q : Sparse n)

def contains (F : Frame) : Prop :=
  ∀ i k z, Q.quote i k = some z → k = F.A ∨ k = F.B ∨ k = F.C

def pad (i : Fin n) (k : ℝ) : Interval :=
  (Q.quote i k).getD ⟨0,max 0 Q.stock.ask,le_max_left ..⟩

def full (F : Frame) : Panel n where
  bid := Q.stock.bid
  ask := Q.stock.ask
  q i := let a := Q.pad i F.A
         let b := Q.pad i F.B
         let c := Q.pad i F.C
         ⟨a.bid,a.ask,b.bid,b.ask,c.bid,c.ask,a.sane,b.sane,c.sane⟩

structure Raw (F : Frame) (w : Plan n) : Prop where
  legal : ∀ i, F.OK (w.1 i)
  stock : Q.stock.bid ≤ w.2 ∧ w.2 ≤ Q.stock.ask
  common : ∀ i, F.Xc 0 (w.1 i) = w.2
  order : ∀ i j, i < j → ∀ k ∈ F.G, F.Xc k (w.1 i) ≤ F.Xc k (w.1 j)
  quoted : ∀ i k z, Q.quote i k = some z →
    z.bid ≤ F.P k (w.1 i) ∧ F.P k (w.1 i) ≤ z.ask

def stage (F : Frame) (a : ℕ) : Plan n → Prop :=
  Round.face (Q.Raw F) F.endpoint F.anchor a

theorem raw_iff {F : Frame} (used : Q.contains F) (w : Plan n) :
    Q.Raw F w ↔ F.Base (Q.full F) w := by
  constructor
  · intro h
    have padded (i : Fin n) (k : ℝ) (hk : 0 ≤ k) :
        (Q.pad i k).bid ≤ F.P k (w.1 i) ∧ F.P k (w.1 i) ≤ (Q.pad i k).ask := by
      unfold pad
      cases e : Q.quote i k with
      | some z => exact h.quoted i k z e
      | none =>
        have b := F.price_bounds hk (h.legal i)
        rw [h.common i] at b
        exact ⟨b.1,b.2.trans (h.stock.2.trans (le_max_right 0 _))⟩
    exact ⟨fun i => ⟨h.legal i,padded i F.A F.hA, padded i F.B (F.hA.trans F.AB.le),
                      padded i F.C F.posC.le⟩,h.stock,h.common,h.order⟩
  · intro h
    refine ⟨fun i => (h.quote i).1,h.stock,h.common,h.order,?_⟩
    intro i k z hz
    have pad_eq : Q.pad i k = z := by simp [pad,hz]
    rw [← pad_eq]
    rcases used i k z hz with rfl | rfl | rfl
    · exact (h.quote i).2.1
    · exact (h.quote i).2.2.1
    · exact (h.quote i).2.2.2

theorem same_faces {F : Frame} (h : Q.contains F) (j : ℕ) :
    Q.stage F j = F.stage (Q.full F) j := by
  have e : Q.Raw F = F.Base (Q.full F) := funext fun w => propext (Q.raw_iff h w)
  unfold stage Frame.stage
  rw [e]

theorem stable {F : Frame} (h : Q.contains F) (j : ℕ) :
    Q.stage F (j+2) = Q.stage F 2 := by
  rw [Q.same_faces h, Q.same_faces h, F.stable]

theorem stable_fixed {F : Frame} (h : Q.contains F)
    (fixed : ∀ x y, Q.Raw F x → Q.Raw F y → x.2 = y.2) (j : ℕ) :
    Q.stage F (j+1) = Q.stage F 1 := by
  rw [Q.same_faces h,Q.same_faces h]
  apply Round.stable_one _ (F.fixed_slices (Q.full F) 0) j
  intro x y hx hy
  exact fixed x y ((Q.raw_iff h x).mpr hx) ((Q.raw_iff h y).mpr hy)

/-- Arbitrary finite horizon, arbitrary cross-date availability, any
positive strip width and any at most three global adjusted strikes.
The same frame works for every round. -/
theorem at_most_three (K : Finset ℝ) (hk : K.card ≤ 3) (hn : ∀ k ∈ K, 0 ≤ k)
    (support : ∀ i k z, Q.quote i k = some z → k ∈ K) {D : ℝ} (hd : 0 < D) :
    ∃ F : Frame, F.D = D ∧ Q.contains F ∧
      (∀ j, Q.stage F (j+2) = Q.stage F 2) ∧
      ((∀ x y, Q.Raw F x → Q.Raw F y → x.2 = y.2) →
        ∀ j, Q.stage F (j+1) = Q.stage F 1) := by
  obtain ⟨F,hf,hcov⟩ := embed_three hd K hk hn
  have h : Q.contains F := fun i k z hz => hcov k (support i k z hz)
  exact ⟨F,hf,h,Q.stable h, Q.stable_fixed h⟩

#print axioms same_faces
#print axioms at_most_three
end Sparse
end
end Lower
