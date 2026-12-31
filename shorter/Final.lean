import shorter.Fatal
import shorter.Live
import shorter.Quotes

/-!
# A four-strike closed calibration family with 5n−4 dates and 10n−9 calls

For every n ≥ 2 the first empty face is n. The terminal survivor has strictly
less than full mass at zero. The theorem concerns the finite calibration
problem. Its financial interpretation via the menu theorem is external.
-/

namespace Shorter
noncomputable section

theorem exact_depth (n : ℕ) (hn : 2 ≤ n) :
    (∀ j < n, ∃ v, face n j v ∧ v.K.zero < 6400*(n:ℝ)) ∧ ¬ ∃ v, face n n v :=
  ⟨fun _ hj => survives hn hj, fatal n hn⟩

theorem earlier {n j k : ℕ} {v : Path} (hj : j ≤ k) (h : face n k v) : face n j v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction m with
  | zero => exact h
  | succ _ ih => exact ih h.1

theorem empty_iff (n : ℕ) (hn : 2 ≤ n) (j : ℕ) : (¬ ∃ v, face n j v) ↔ n ≤ j := by
  constructor
  · intro h
    apply le_of_not_gt
    intro hj
    obtain ⟨v,hv,_⟩ := survives hn hj
    exact h ⟨v,hv⟩
  · rintro hj ⟨v,hv⟩
    exact fatal n hn ⟨v,earlier hj hv⟩

/-- The count, all price and calendar checks, and first failure refer to the
same market, with no restriction on the feasible paths beyond Market. -/
structure Certificate (n : ℕ) : Prop where
  dates : (schedule n).length = 5*n-4
  options : calls n (schedule n) = 10*n-9
  unique : (schedule n).Nodup
  complete : ∀ i t, (i,t) ∈ schedule n ↔ present n i t
  per_date : ∀ d ∈ schedule n, (book n d.1 d.2).length ≤ 3 ∧
    ((book n d.1 d.2).map Quote.strike).Nodup
  strikes : ∀ s : ℕ, (∃ d ∈ schedule n,
    s ∈ ((book n d.1 d.2).map Quote.strike).map (· + 3)) ↔ s ∈ [9,17,21,24]
  stock : Spread n (125120*(n:ℝ)) (126720*n)
  prices : ∀ d ∈ schedule n, ∀ q ∈ book n d.1 d.2, Spread n (q.lower n) (q.upper n)
  listed : ∀ v, Market n v → ∀ d ∈ schedule n, Listed n v d.1 d.2
  ordered : ∀ v, Market n v → (schedule n).Pairwise (follows v)
  fixed : ∀ v, Market n v → v.m = 126720*(n:ℝ)
  live : ∀ j < n, ∃ v, face n j v ∧ v.K.zero < 6400*(n:ℝ)
  failure : ∀ j, (¬ ∃ v, face n j v) ↔ n ≤ j

theorem refinement (n : ℕ) (hn : 2 ≤ n) : Certificate n := by
  obtain ⟨hd,hc⟩ := counts n hn
  refine ⟨hd,hc,schedule_nodup n,mem_schedule hn,?_,actual_strikes hn,initial_spread hn,
    option_spreads hn,?_,fun _ h => h.calendars hn,fun _ h => fixed_mean hn h,
    (exact_depth n hn).1,empty_iff n hn⟩
  · intro d _
    have h := by_date n d.1 d.2
    exact ⟨h.1,h.2.1⟩
  · rintro v h ⟨i,t⟩ hd
    exact h.listing i t ((mem_schedule hn i t).mp hd)

end
end Shorter
