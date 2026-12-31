import shorter.BoundedLaws

/-!
# Necessary tail capacity and the early failure at equality

On the grid with terminal point 27+h we represent the entire closed face
without a recession variable. There is no upper deletion, since the
stock has a finite upper bound. At equality the first zero-mass deletion
has already occurred on the initial face.
-/
namespace Shorter.Capped
noncomputable section
open Four (Row grid Calendar Legal inlet outlet relay)
open Four.Extinction (lock f_bound g_bound hi_bound chord_bound low_nonneg
  lower_identity chord strip_le pass emit)

def cover (h : ℝ) (p : Row) : Prop := p.excess ≤ h * p.high

def start (h : ℝ) (n : ℕ) (v : Path) : Prop :=
  Market n v ∧ ∀ i t, present n i t → cover h (date v i t)

def stage (h : ℝ) (n : ℕ) : ℕ → Path → Prop
  | 0, v => start h n v
  | j+1, v => stage h n j v ∧ ∀ i t, present n i t →
    ((∀ u, stage h n j u → (date u i t).low = 0) → (date v i t).zero = 0)

variable {n i j : ℕ} {h : ℝ} {v : Path}

lemma initial (a : stage h n j v) : start h n v := by
  induction j with
  | zero => exact a
  | succ _ ih => exact ih a.1

lemma restrict_stage (a : stage h n j v) (hi : i ≤ j) : stage h n i v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction m with
  | zero => exact a
  | succ m ih => exact ih a.1

theorem projects (a : stage h n j v) : face n j v := by
  induction j generalizing v with
  | zero => exact a.1
  | succ j ih =>
    refine ⟨ih a.1,?_⟩
    intro i t ht
    refine ⟨fun e => a.2 i t ht (fun u hu => e u (ih hu)),?_⟩
    intro b
    have s := initial a
    have hz := b v (ih a.1)
    have he := s.2 _ _ ht
    unfold cover at he
    rw [hz,mul_zero] at he
    have z : 0 ≤ (date v i t).excess := by
      have hl := (s.1.listing i t ht).1.1
      generalize date v i t = p at hl ⊢
      clear he hz
      induction hl with
      | empty r hr => exact hr
      | add _ _ _ _ _ _ _ _ ih' => exact ih'
    exact le_antisymm he z

theorem upper (hn : 2 ≤ n) (a : stage h n j v) : j < n := by
  by_contra! h
  exact fatal n hn ⟨v,earlier h (projects a)⟩

lemma profile {p : Row} (ok : Legal p) :
    p.C 27 = p.excess ∧ p.C 24 = p.excess + 3*p.high ∧ 0 ≤ p.zero := by
  induction ok with
  | empty r hr => simp [Four.ray]
  | add y s u hy _ _ hu _ ih =>
    simp [grid] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num [Four.addPoint,ih.1,ih.2.1]
    all_goals first | exact ih.2.2 | exact add_nonneg hu ih.2.2 | constructor <;> linarith [ih.2.2]

/-- The input quotes force the excess at G₁ even before any deletion.
Moreover the zero mass at F₁ consumes some of G₁'s lifting capacity. -/
theorem bottleneck (hn : 2 ≤ n) (hv : Market n v) :
    (v.blk 0).G.excess = 6400*(n:ℝ) ∧
    (v.blk 0).G.high + (v.blk 0).F.zero ≤ 1280*(n:ℝ)+64 := by
  have hc := hv.core 0 (by omega)
  have hi : inlet n (0:ℕ) ≤ (v.blk 0).F.C 18 := by simpa using opening_bound hv
  have a := (lock hc hv.initial.2 hi).1
  have b := f_bound hc hv.initial.2 hi
  have c := g_bound hc
  have d := hi_bound hc
  have e := chord hc.sg.1
  have f := hc.gh 21 (by simp [grid])
  have g := hc.gh 27 (by simp [grid])
  have w : (v.blk 0).H.C 27 ≤ (v.blk 0).H.F 21 := strip_le hc.sh.1 21
  obtain ⟨e27,e24,_⟩ := profile hc.sg.1
  unfold outlet at b c
  unfold relay at d
  norm_num at b c d
  have z : (v.blk 0).G.excess = 6400*(n:ℝ) := by
    linarith only [a,b,c,d,e,f,g,w,hc.ht.2,e27]
  refine ⟨z,?_⟩
  have cl := lower_identity hc.sf.1
  have hl := low_nonneg hc.sf.1
  linarith only [cl,hl,hc.sf.2.1,hc.sf.2.2,fixed_mean hn hv,d,e,f,e24,e27,z]

theorem required (hh : 0 < h) (hn : 2 ≤ n) (s : start h n v) :
    6400*(n:ℝ) + h*(v.blk 0).F.zero ≤ h*(1280*(n:ℝ)+64) := by
  obtain ⟨he,hb⟩ := bottleneck hn s.1
  have x : (v.blk 0).G.excess ≤ h*(v.blk 0).G.high :=
    s.2 0 (.old .g) (show 0 < n-1 by omega)
  linarith only [he,x,mul_le_mul_of_nonneg_left hb hh.le]

def threshold (n : ℕ) : ℝ := (6400*(n:ℝ))/(1280*n+64)

theorem need (hh : 0 < h) (hn : 2 ≤ n) (s : start h n v) : threshold n ≤ h := by
  unfold threshold
  apply (div_le_iff₀ (by positivity)).mpr
  have hz := (profile (s.1.core 0 (by omega)).sf.1).2.2
  linarith only [required hh hn s,mul_nonneg hh.le hz]

theorem upfront (hh : 0 < h) (hn : 2 ≤ n) (s : start h n v) (ht : h ≤ threshold n) :
    (v.blk 0).F.zero = 0 := by
  have z := (profile (s.1.core 0 (by omega)).sf.1).2.2
  have a := (le_div_iff₀ (by positivity : (0:ℝ) < 1280*n+64)).mp ht
  have b := required hh hn s
  by_contra no
  linarith only [b,a,mul_pos hh (lt_of_le_of_ne z (Ne.symm no))]

/-- The first block requires no wait at the boundary. Later blocks each
consume at most one more round. -/
theorem fast (hh : 0 < h) (hn : 2 ≤ n) (ht : h ≤ threshold n)
    (hi : i < n-1) (hv : stage h n i v) :
    inlet n i ≤ (v.blk i).F.C 18 ∧ (v.blk i).F.zero = 0 := by
  induction i generalizing v with
  | zero => exact ⟨by simpa using opening_bound (initial hv).1,upfront hh hn (initial hv) ht⟩
  | succ i ih =>
    have next (u : Path) (hu : stage h n i u) : inlet n ((i+1:ℕ):ℝ) ≤ (u.blk (i+1)).F.C 18 := by
      have r := ih (by omega) hu
      have a := (initial hu).1
      simpa using pass (a.core i (by omega)) (a.link i hi) a.initial.2 r.1 r.2
    refine ⟨next v hv.1,(hv.2 (i+1) (.old .f) hi) ?_⟩
    intro u hu
    have a := (initial hu).1
    exact (lock (a.core _ hi) a.initial.2 (next u hu)).2

theorem terminal_bound (hh : 0 < h) (hn : 2 ≤ n) (ht : h ≤ threshold n)
    (hv : stage h n (n-2) v) :
    14080*(n:ℝ) + 384*((n:ℝ)-1) ≤ v.K.C 21 := by
  have hv' := (initial hv).1
  have hi : n-2 < n-1 := by omega
  have b := hv'.core (n-2) hi
  have x := fast hh hn ht hi hv
  have hk : 21 ∈ grid := by simp [grid]
  have t := (emit b hv'.initial.2 x.1 x.2).2
  have e := (t.trans (b.hi _ hk)).trans (hv'.finish _ hk)
  unfold relay at e
  rw [Nat.cast_sub hn] at e
  norm_num at e
  linarith only [e]

theorem early (hh : 0 < h) (hn : 2 ≤ n) (ht : h ≤ threshold n) :
    ¬ ∃ v, stage h n (n-1) v := by
  rintro ⟨v,hv⟩
  have a : stage h n (n-2+1) v := by rwa [show n-2+1=n-1 by omega]
  have z : v.K.zero = 0 := (a.2 (n-1) .k rfl) (fun u hu =>
    (terminal_lock hn (initial hu).1 (terminal_bound hh hn ht hu)).1)
  have hr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith only [z,(terminal_lock hn (initial a.1).1 (terminal_bound hh hn ht a.1)).2,hr]

#print axioms early
end
end Shorter.Capped
