import lower.Defs

/-! Finite joint laws and the two one-date facts needed by the lower bound. -/
namespace Lower
noncomputable section

structure Law where
  p : ℝ → ℝ
  r : ℝ

def Good (G : Finset ℝ) (u : Law) : Prop :=
  (∀ y ∈ G, 0 ≤ u.p y) ∧ (∑ y ∈ G, u.p y) = 1 ∧ 0 ≤ u.r

def eval (G : Finset ℝ) (u : Law) : Form :=
  fun f s => (∑ y ∈ G, u.p y * f y) + u.r * s

def X (G : Finset ℝ) (u : Law) (k : ℝ) : ℝ := eval G u (c k) 1

/-- Even outside the grid the lifted majorant is required to dominate. -/
def HasMax (G : Finset ℝ) : Prop :=
  ∀ (u v : Law), Good G u → Good G v →
    ∃ w : Law, Good G w ∧
      (∀ k : ℝ, max (X G u k) (X G v k) ≤ X G w k) ∧
      (∀ k ∈ G, X G w k = max (X G u k) (X G v k))

def marks (G : Finset ℝ) (D y : ℝ) : Finset ℝ :=
  (G ∪ G.image (c D)).filter (fun s => c D y ≤ s ∧ s ≤ y)

abbrev Joint := ℝ → ℝ → ℝ

def premium (G : Finset ℝ) (D r : ℝ) (w : Joint) (k : ℝ) : ℝ :=
  (∑ y ∈ G, ∑ s ∈ marks G D y, w y s * c k s) + r

def Assigned (G : Finset ℝ) (D : ℝ) (u : Law) (w : Joint) : Prop :=
  (∀ y ∈ G, ∀ s ∈ marks G D y, 0 ≤ w y s) ∧
  (∀ y ∈ G, (∑ s ∈ marks G D y, w y s) = u.p y)

def InBox (A B C : ℝ) (q : Quotes) (f : ℝ → ℝ) : Prop :=
  (q.bidA ≤ f A ∧ f A ≤ q.askA) ∧ (q.bidB ≤ f B ∧ f B ≤ q.askB) ∧
  (q.bidC ≤ f C ∧ f C ≤ q.askC)

def Fits (A B C D : ℝ) (q : Quotes) (u : Law) : Prop :=
  ∃ w, Assigned (nodes A B C D) D u w ∧
    InBox A B C q (premium (nodes A B C D) D u.r w)

def Projection (A B C D : ℝ) : Prop :=
  ∀ (q : Quotes) (u : Law), Good (nodes A B C D) u →
    (Fits A B C D q u ↔ Tests A B C D q (eval (nodes A B C D) u))

end
end Lower
