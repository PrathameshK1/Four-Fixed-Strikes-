import shorter.Export
import Mathlib.Data.Nat.Prime.Basic

/-! Exact price resolution of the short four-strike schedule.
All tests concern premiums, including both sides of the initial quote.
The raw CSV uses a convenient denominator. This module proves which
integer tick counts per unit represent precisely the same prices. -/

namespace Shorter.Export

/-- The least integer number of ticks per unit, at depth at least two. -/
def leastUnits (n : ℕ) : ℕ := if n % 7 = 2 then 100*n else 700*n

def dividesPrice (n q : ℕ) (p : ℤ) : Prop :=
  44800*(n:ℤ) ∣ q*p

def onGrid (n q : ℕ) : Prop :=
  dividesPrice n q (initial n).1 ∧ dividesPrice n q (initial n).2 ∧
  ∀ d ∈ schedule n, ∀ x ∈ tickbook n d.1 d.2,
    dividesPrice n q x.2.1 ∧ dividesPrice n q x.2.2

private theorem all_ticks (n i : ℕ) (t : Phase) (x : Line)
    (hx : x ∈ tickbook n i t) :
    (64:ℤ) ∣ x.2.1 ∧ (64:ℤ) ∣ x.2.2 := by
  cases t with
  | old p =>
    revert hx x
    cases p <;> simp only [tickbook,buy,sell,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;> omega
  | k =>
    simp only [tickbook,buy,sell,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> dsimp <;> omega

private theorem coarse_ticks (n i : ℕ) (t : Phase) (x : Line)
    (hn : n % 7 = 2) (hx : x ∈ tickbook n i t) :
    (448:ℤ) ∣ x.2.1 ∧ (448:ℤ) ∣ x.2.2 := by
  cases t with
  | old p =>
    revert hx x
    cases p <;> simp only [tickbook,buy,sell,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;> omega
  | k =>
    simp only [tickbook,buy,sell,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl <;> dsimp <;> omega

private theorem grid_exists (n : ℕ) : onGrid n (leastUnits n) := by
  have small (p : ℤ) (hp : (64:ℤ) ∣ p) : dividesPrice n (700*n) p := by
    obtain ⟨k,rfl⟩ := hp
    refine ⟨k,?_⟩
    push_cast
    ring
  have big (p : ℤ) (hp : (448:ℤ) ∣ p) : dividesPrice n (100*n) p := by
    obtain ⟨k,rfl⟩ := hp
    refine ⟨k,?_⟩
    push_cast
    ring
  unfold leastUnits
  split
  · rename_i h
    refine ⟨big _ ?_, big _ ?_,?_⟩
    · simp only [initial]; omega
    · simp only [initial]; omega
    · rintro ⟨i,t⟩ _ x hx
      exact ⟨big _ (coarse_ticks n i t x h hx).1, big _ (coarse_ticks n i t x h hx).2⟩
  · refine ⟨small _ ?_, small _ ?_,?_⟩
    · simp only [initial]; omega
    · simp only [initial]; omega
    · rintro ⟨i,t⟩ _ x hx
      exact ⟨small _ (all_ticks n i t x hx).1, small _ (all_ticks n i t x hx).2⟩

private theorem hundred {n q : ℕ} (hn : 2 ≤ n) (h : onGrid n q) : 100*n ∣ q := by
  by_cases h₂ : n = 2
  · subst n
    have g := (h.2.2 (0,.old .g) ((mem_schedule hn _ _).mpr (by simp [present,Four.present]))
      (sell 2 17 (7*(20480*2+576*0+192))) (by simp [tickbook])).2
    change (448*200:ℤ) ∣ (q:ℤ)*(448*643) at g
    rw [mul_left_comm] at g
    have v := Int.dvd_of_mul_dvd_mul_left (by norm_num : (448:ℤ)≠0) g
    have w : 200 ∣ q*643 := Int.natCast_dvd_natCast.mp (by push_cast; exact v)
    obtain ⟨b,hb⟩ := w
    exact ⟨107*b-344*q,by omega⟩
  have g := (h.2.2 (0,.old .j)
    ((mem_schedule hn _ _).mpr (by simp only [present,Four.present]; omega))
    (buy n 21 (7*(20480*(n:ℤ)+64*(0+1)))) (by simp [tickbook])).1
  have a := h.2.1
  simp only [dividesPrice,initial] at a
  simp only [dividesPrice,buy] at g
  have p := Int.dvd_sub (Int.dvd_add a g) (Int.dvd_mul_right (44800*(n:ℤ)) (23*q))
  have eq : (q:ℤ) * (887040*n) + q * (7*(20480*n+64*(0+1))) -
             44800*n*(23*q) = 448*q := by ring
  rw [eq, show 44800*(n:ℤ) = 448*(100*n) by ring] at p
  exact Int.natCast_dvd_natCast.mp (by push_cast; exact Int.dvd_of_mul_dvd_mul_left (by norm_num : (448:ℤ)≠0) p)

private theorem necessary {n q : ℕ} (hn : 2 ≤ n) (h : onGrid n q) : leastUnits n ∣ q := by
  obtain ⟨k,rfl⟩ := hundred hn h
  unfold leastUnits
  split
  · exact dvd_mul_right _ _
  rename_i hne
  have z := (h.2.2 (n-1,.k) ((mem_schedule hn _ _).mpr rfl)
    (buy n 9 (634880*n-576*((n:ℤ)-1))) (by simp [tickbook])).1
  simp only [dividesPrice,buy] at z
  push_cast at z
  rw [show 44800*(n:ℤ) = (6400*n)*7 by ring,
      show (100:ℤ)*n*k*(634880*n-576*(n-1)) = (6400*n)*(k*(9911*n+9)) by ring] at z
  have a := Int.dvd_of_mul_dvd_mul_left (by omega : 6400*(n:ℤ)≠0) z
  have b : 7 ∣ k*(9911*n+9) := Int.natCast_dvd_natCast.mp (by push_cast; exact a)
  have c : 7 ∣ k := ((show Nat.Prime 7 by decide).dvd_mul.mp b).resolve_right (by omega)
  obtain ⟨t,rfl⟩ := c
  exact ⟨t,by ring⟩

theorem grid_iff {n q : ℕ} (hn : 2 ≤ n) : onGrid n q ↔ leastUnits n ∣ q := by
  refine ⟨necessary hn, ?_⟩
  rintro ⟨m,rfl⟩
  have scale {p : ℤ} (hp : dividesPrice n (leastUnits n) p) :
      dividesPrice n (leastUnits n*m) p := by
    unfold dividesPrice at *
    rw [Nat.cast_mul, mul_right_comm]
    exact dvd_mul_of_dvd_left hp _
  have h := grid_exists n
  exact ⟨scale h.1,scale h.2.1,fun d hd x hx =>
    ⟨scale (h.2.2 d hd x hx).1,scale (h.2.2 d hd x hx).2⟩⟩

/-- Largest available depth when the tick count per unit may be chosen
freely, up to a resolution budget b. A fixed required grid is different. -/
def budgetDepth (b : ℕ) : ℕ := 2 + 7*((b/100-2)/7)

theorem budget_iff {b : ℕ} (hb : 200 ≤ b) :
    2 ≤ budgetDepth b ∧
    (∃ q, 0 < q ∧ q ≤ b ∧ onGrid (budgetDepth b) q) ∧
    ∀ n q, 2 ≤ n → 0 < q → q ≤ b → onGrid n q → n ≤ budgetDepth b := by
  have h : 2 ≤ budgetDepth b := by unfold budgetDepth; omega
  have he : leastUnits (budgetDepth b) = 100*budgetDepth b := by
    unfold leastUnits budgetDepth
    split <;> omega
  refine ⟨h, ⟨leastUnits (budgetDepth b),?_,?_,(grid_iff h).mpr (dvd_refl _)⟩,?_⟩
  · omega
  · unfold budgetDepth at *
    omega
  · intro n q hn hq hqb hf
    have hq' := Nat.le_of_dvd hq ((grid_iff hn).mp hf)
    unfold budgetDepth
    unfold leastUnits at hq'
    split at hq' <;> omega

def convert (n q : ℕ) (p : ℤ) : ℤ := (q*p)/(44800*(n:ℤ))

theorem convert_exact {n q : ℕ} {p : ℤ} (h : dividesPrice n q p) :
    convert n q p * (44800*(n:ℤ)) = q*p :=
  Int.ediv_mul_cancel h

theorem convert_all {n : ℕ} (hn : 2 ≤ n) :
    let q := leastUnits n
    let good := fun p => convert n q p * (44800*(n:ℤ)) = q*p
    good (initial n).1 ∧ good (initial n).2 ∧
    ∀ d ∈ schedule n, ∀ x ∈ tickbook n d.1 d.2, good x.2.1 ∧ good x.2.2 := by
  have h := (grid_iff (q:=leastUnits n) hn).mpr (dvd_refl _)
  exact ⟨convert_exact h.1,convert_exact h.2.1,fun d hd x hx =>
    ⟨convert_exact (h.2.2 d hd x hx).1,convert_exact (h.2.2 d hd x hx).2⟩⟩

#print axioms grid_iff
#print axioms budget_iff
#print axioms convert_all
end Shorter.Export
