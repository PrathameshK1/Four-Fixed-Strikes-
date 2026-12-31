import lower.StripSplit

/-! The three-strike strip support tests are closed under pointwise maxima
of shadow curves. The theorem takes exactly the abstract linearity and
comparison hypotheses of StripClosure in lower/Defs.lean. -/
namespace Lower

theorem stripClosure {A B C D : ℝ} (hA : 0 ≤ A) (hB : A < B)
    (hC : B < C) (hD : 0 < D) : StripClosure A B C D := by
  intro q L M N hL hM hN hdom hmax htestL htestM a b d
  let P : Strip.Setup A B C D :=
    ⟨hA,hB,hC,hD,q,L,M,N,hL,hM,hN,hdom,hmax,htestL,htestM⟩
  exact Strip.pass_all P a b d

#print axioms stripClosure
end Lower
