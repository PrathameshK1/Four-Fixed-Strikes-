import lower.Cells

/-! Passing a maximum through the one-date assignment problem, and reading
the two endpoint coordinates from a shadow curve. -/
namespace Lower
noncomputable section

lemma linear_eval (A B C D : ℝ) (u : Law) :
    Linear A B C D (eval (nodes A B C D) u) := by
  constructor
  · intro f g v w
    simp only [eval,mul_add,Finset.sum_add_distrib]
    ring
  · intro a f v
    unfold eval
    rw [mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by ring
    · ring
  · intro f g v w h he
    unfold eval
    rw [he]
    exact congrArg (· + u.r * w)
      (Finset.sum_congr rfl fun x hx => by rw [h x (in_nodes.mp hx)])

namespace Frame
variable (F : Frame)

lemma high (u : Row) : F.Xc F.H u = tail u := by
  rw [F.x_eval, Finset.sum_eq_zero,zero_add]
  intro y hy
  simp [c,max_eq_right (sub_nonpos.mpr (F.limits hy).2)]

lemma low_formula {u : Row} (h : F.OK u) {k : ℝ} (hk : 0 ≤ k)
    (gap : ∀ y ∈ F.G, 0 < y → y < k → F.mass y u = 0) :
    F.Xc k u = F.Xc 0 u - k + F.mass 0 u * k := by
  have eq : ∀ y ∈ F.G, F.mass y u * c k y =
      (F.mass y u * c 0 y - F.mass y u*k) +
      (if y=(0:ℝ) then F.mass 0 u*k else 0) := by
    intro y hy
    split
    next e =>
      subst y
      simp [c,max_eq_right (neg_nonpos.mpr hk)]
    next e =>
      by_cases lt : y < k
      · simp [gap y hy (lt_of_le_of_ne (F.limits hy).1 (Ne.symm e)) lt]
      · rw [c,c,max_eq_left (sub_nonneg.mpr (le_of_not_gt lt)),
            max_eq_left (sub_nonneg.mpr (F.limits hy).1)]
        ring
  rw [F.x_eval, F.x_eval, Finset.sum_congr rfl eq,Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← F.tot_eval,h.2.1]
  simp only [Finset.sum_ite_eq',if_pos F.zero]
  ring

lemma first_formula {u : Row} (h : F.OK u) :
    F.Xc F.g u = F.Xc 0 u - F.g + F.mass 0 u * F.g :=
  F.low_formula h F.gInfo.2.le (fun _ hy hp hl => False.elim ((not_lt.mpr (F.first hy hp)) hl))

def Legal (q : Quotes) (u : Row) : Prop :=
  F.OK u ∧ InBox F.A F.B F.C q (fun k => F.P k u)

def law (u : Row) : Law := ⟨fun y => F.mass y u,tail u⟩

lemma shadow_eval (u : Row) (k : ℝ) : X F.G (F.law u) k = F.Xc k u := by
  simp [X,eval,law,F.x_eval]

lemma toLaw {u : Row} {q : Quotes} (hu : F.Legal q u) :
    Good F.G (F.law u) ∧ Fits F.A F.B F.C F.D q (F.law u) := by
  refine ⟨⟨?_,?_,hu.1.2.2⟩,u.1,⟨?_,?_⟩,?_⟩
  · intro y hy
    change 0 ≤ F.mass y u
    rw [F.m_eval]
    exact Finset.sum_nonneg fun s hs => hu.1.1 _ _ ⟨hy,hs⟩
  · exact (F.tot_eval u).symm.trans hu.1.2.1
  · intro y hy s hs
    exact hu.1.1 _ _ ⟨hy,hs⟩
  · intro y _
    exact (F.m_eval u y).symm
  · have eq : premium F.G F.D (F.law u).r u.1 = fun k => F.P k u := by
      funext k
      rw [F.p_eval]
      rfl
    rw [show nodes F.A F.B F.C F.D = F.G from rfl,eq]
    exact hu.2

lemma ofLaw {w : Law} {q : Quotes} (hw : Good F.G w) (ht : Fits F.A F.B F.C F.D q w) :
    ∃ u : Row, F.Legal q u ∧ ∀ k, F.Xc k u = X F.G w k := by
  obtain ⟨v,hv,hq⟩ := ht
  let u : Row := (v,w.r)
  have hm : ∀ y ∈ F.G, F.mass y u = w.p y :=
    fun y hy => (F.m_eval u y).trans (hv.2 y hy)
  refine ⟨u,⟨⟨?_,?_,hw.2.2⟩,?_⟩,?_⟩
  · intro y s hy
    exact hv.1 y hy.1 s hy.2
  · rw [F.tot_eval,Finset.sum_congr rfl hm,hw.2.1]
  · have ep : (fun k => F.P k u) = premium F.G F.D w.r v := by
      funext k
      rw [F.p_eval]; rfl
    rw [ep]
    exact hq
  · intro k
    rw [F.x_eval, X, eval,mul_one]
    exact congrArg (· + w.r) (Finset.sum_congr rfl fun y hy => by rw [hm y hy])

def Joins := ∀ (q : Quotes) (u v : Row), F.Legal q u → F.Legal q v →
  ∃ w, F.Legal q w ∧ ∀ k ∈ F.G, F.Xc k w = max (F.Xc k u) (F.Xc k v)

lemma joins_of (hp : Projection F.A F.B F.C F.D)
    (hm : HasMax F.G) (hs : StripClosure F.A F.B F.C F.D) : F.Joins := by
  intro q u v hu hv
  obtain ⟨gu,fu⟩ := F.toLaw hu
  obtain ⟨gv,fv⟩ := F.toLaw hv
  obtain ⟨w,gw,outside,on⟩ := hm _ _ gu gv
  have fw := (hp q w gw).mpr (hs q _ _ _
    (linear_eval _ _ _ _ (F.law u)) (linear_eval _ _ _ _ (F.law v))
    (linear_eval _ _ _ _ w) outside (fun k hk => on k (in_nodes.mpr hk))
    ((hp q _ gu).mp fu) ((hp q _ gv).mp fv))
  obtain ⟨r,hr,eq⟩ := F.ofLaw gw fw
  exact ⟨r,hr,fun k hk => by rw [eq k,on k hk,F.shadow_eval,F.shadow_eval]⟩

end Frame
end
end Lower
