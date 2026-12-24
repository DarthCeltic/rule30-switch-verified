import Mathlib

/-!
# Direct audit of the Q1 seed orbit of Rule 30

Rule 30 local rule: F(l,c,r) = xor l (c || r), i.e. Wolfram code 30.
The seed configuration has a single true cell at position 0 at time 0.
Everything below is about finite prefixes and elementary structural facts;
nothing here decides Wolfram's Rule 30 Problem 1.
-/

set_option maxRecDepth 10000

namespace Rule30Seed

def F (l c r : Bool) : Bool := xor l (c || r)

/-- Spacetime configuration starting from the single-cell seed at (0,0). -/
def X : Nat → Int → Bool
  | 0, i => decide (i = 0)
  | t + 1, i => F (X t (i - 1)) (X t i) (X t (i + 1))

@[simp] theorem F_false_false_false : F false false false = false := rfl
@[simp] theorem F_false_false_true : F false false true = true := rfl
@[simp] theorem F_true_false_false : F true false false = true := rfl
@[simp] theorem F_false_true (b : Bool) : F false b true = true := by cases b <;> rfl

/-- Light-cone support: the row at time t is zero strictly outside [-t,t]. -/
theorem X_pos_gt : ∀ (t : Nat) (i : Int), (t : Int) < i → X t i = false := by
  intro t
  induction t with
  | zero =>
      intro i hi
      simp [X]
      omega
  | succ t ih =>
      intro i hi
      have h1 : X t (i - 1) = false := ih (i - 1) (by omega)
      have h2 : X t i = false := ih i (by omega)
      have h3 : X t (i + 1) = false := ih (i + 1) (by omega)
      simp [X, F, h1, h2, h3]

theorem X_neg_lt : ∀ (t : Nat) (i : Int), i < -(t : Int) → X t i = false := by
  intro t
  induction t with
  | zero =>
      intro i hi
      simp [X]
      omega
  | succ t ih =>
      intro i hi
      have h1 : X t (i - 1) = false := ih (i - 1) (by omega)
      have h2 : X t i = false := ih i (by omega)
      have h3 : X t (i + 1) = false := ih (i + 1) (by omega)
      simp [X, F, h1, h2, h3]

/-- Both extreme cells on the light-cone boundary are always true. -/
theorem X_right_edge : ∀ t : Nat, X t (t : Int) = true := by
  intro t
  induction t with
  | zero => simp [X]
  | succ t ih =>
      have hgt1 : X t ((t : Int) + 1) = false := X_pos_gt t ((t : Int) + 1) (by omega)
      have hgt2 : X t ((t : Int) + 2) = false := X_pos_gt t ((t : Int) + 2) (by omega)
      simp only [X]
      push_cast
      have e0 : (t : Int) + 1 - 1 = (t : Int) := by omega
      have e2 : (t : Int) + 1 + 1 = (t : Int) + 2 := by omega
      rw [e0, ih, hgt1, e2, hgt2]
      rfl

theorem X_left_edge : ∀ t : Nat, X t (-(t : Int)) = true := by
  intro t
  induction t with
  | zero => simp [X]
  | succ t ih =>
      have hlt1 : X t (-((t : Int) + 2)) = false := X_neg_lt t (-((t : Int) + 2)) (by omega)
      have hlt2 : X t (-((t : Int) + 1)) = false := X_neg_lt t (-((t : Int) + 1)) (by omega)
      simp only [X]
      push_cast
      have hlt1' : X t (-((t : Int) + 1) - 1) = false := hlt1
      have hlt2' : X t (-((t : Int) + 1)) = false := hlt2
      have e2 : -((t : Int) + 1) + 1 = -(t : Int) := by omega
      rw [hlt1', hlt2', e2, ih]
      rfl

/-- Right-boundary diagonal `R d t = x(t, t-d)`. -/
def R (d t : Nat) : Bool := X t ((t : Int) - (d : Int))
/-- Left-boundary diagonal `D d t = x(t, -t+d)`. -/
def D (d t : Nat) : Bool := X t (-(t : Int) + (d : Int))

theorem R_zero (t : Nat) : R 0 t = true := by
  simp [R, X_right_edge]

theorem R_one_step (t : Nat) : R 1 (t + 1) = ! (R 1 t) := by
  simp only [R, X]
  push_cast
  norm_num
  rw [X_right_edge]
  have hout : X t ((t : Int) + 1) = false := X_pos_gt t ((t : Int) + 1) (by omega)
  rw [hout]
  simp [F]

theorem R_step (d t : Nat) (hd : 2 ≤ d) :
    R d (t + 1) = F (R d t) (R (d - 1) t) (R (d - 2) t) := by
  simp only [R, X]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd]
  norm_num
  congr 2 <;> omega

theorem D_zero (t : Nat) : D 0 t = true := by
  simp [D, X_left_edge]

theorem D_one_zero : D 1 0 = false := by
  decide

theorem D_one_step (t : Nat) : D 1 (t + 1) = true := by
  simp only [D, X]
  push_cast
  norm_num
  rw [X_left_edge]
  have hout : X t (-(t : Int) - 1) = false := X_neg_lt t (-(t : Int) - 1) (by omega)
  rw [hout]
  rfl

theorem D_step (d t : Nat) (hd : 2 ≤ d) :
    D d (t + 1) = F (D (d - 2) t) (D (d - 1) t) (D d t) := by
  simp only [D, X]
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub hd]
  norm_num
  congr 2 <;> omega

/-! ### Exact bitmask simulation and certified initial center prefix -/

/-- One Rule 30 step on a finite-width bitmask (bit i = cell at position i). -/
def stepMask (n : Nat) : Nat := ((n <<< 1) ^^^ (n ||| (n >>> 1)))
def iterMask : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterMask k (stepMask n)

theorem iterMask_succ (t n : Nat) : iterMask (t + 1) n = stepMask (iterMask t n) := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
      simp only [iterMask]
      exact ih (stepMask n)

theorem stepMask_testBit_succ (n i : Nat) :
    (stepMask n).testBit (i + 1) = F (n.testBit i) (n.testBit (i + 1)) (n.testBit (i + 2)) := by
  unfold stepMask F
  rw [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have h1 : decide (i + 1 ≥ 1) = true := by simp
  have h2 : i + 1 - 1 = i := by omega
  have h3 : 1 + (i + 1) = i + 2 := by omega
  rw [h1, h2, h3]
  simp

theorem one_shiftLeft_testBit (T i : Nat) : (1 <<< T).testBit i = decide (i = T) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  exact decide_eq_decide.mpr (eq_comm)

/-- Window lemma: for `t ≤ i` and `i+t ≤ 2T`, the bitmask row agrees with `X`
after translating position `i` to coordinate `i-T`. -/
theorem iterMask_testBit_window (T : Nat) :
    ∀ (t : Nat) (i : Nat), t ≤ T → t ≤ i → i + t ≤ 2 * T →
      (iterMask t (1 <<< T)).testBit i = X t ((i : Int) - (T : Int)) := by
  intro t
  induction t with
  | zero =>
      intro i hT hi0 hi2
      simp only [iterMask]
      rw [one_shiftLeft_testBit]
      simp only [X]
      by_cases h : i = T
      · simp [h]
      · have h' : (i : Int) - (T : Int) ≠ 0 := by omega
        simp [h, h']
  | succ t ih =>
      intro i hT hi h2
      have hi_ge : i ≥ 1 := by omega
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have htime : t ≤ T := by omega
      rw [iterMask_succ, stepMask_testBit_succ]
      have h0 : (iterMask t (1 <<< T)).testBit j = X t ((j : Int) - (T : Int)) := by
        apply ih j htime (by omega) (by omega)
      have h1 : (iterMask t (1 <<< T)).testBit (j + 1) = X t (((j + 1 : Nat) : Int) - (T : Int)) := by
        apply ih (j + 1) htime (by omega) (by omega)
      have h2' : (iterMask t (1 <<< T)).testBit (j + 2) = X t (((j + 2 : Nat) : Int) - (T : Int)) := by
        apply ih (j + 2) htime (by omega) (by omega)
      rw [h0, h1, h2']
      simp only [X]
      have e0 : ((j : Int) - (T : Int)) = (((j + 1 : Nat) : Int) - (T : Int)) - 1 := by omega
      have e2 : (((j + 2 : Nat) : Int) - (T : Int)) = (((j + 1 : Nat) : Int) - (T : Int)) + 1 := by omega
      rw [e0, e2]

/-- Center bit of the bitmask simulation equals the true center column `X t 0`. -/
theorem center_eq_X (T t : Nat) (ht : t ≤ T) :
    (iterMask t (1 <<< T)).testBit T = X t 0 := by
  have h := iterMask_testBit_window T t T ht (by omega) (by omega)
  have e : (T : Int) - (T : Int) = 0 := by omega
  simpa [e] using h

def centerPrefix (T : Nat) : List Bool :=
  List.ofFn (fun t : Fin T => (iterMask t.val (1 <<< T)).testBit T)

theorem centerPrefix_eq_X (T : Nat) :
    centerPrefix T = List.ofFn (fun t : Fin T => X t.val 0) := by
  apply congrArg List.ofFn
  funext t
  exact center_eq_X T t.val (by omega)

/-- Kernel-checked (`decide`, no `native_decide`) 256-bit prefix: the first 256
terms of the Rule 30 center column from the single black cell, matching OEIS
A051023 through term 100000. -/
theorem centerPrefix_256_eq : centerPrefix 256 = [
true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,false,true,true,true,true,true] := by
  decide

/-- Kernel-checked 512-bit prefix of the Rule 30 center column from the seed. -/
theorem centerPrefix_512_eq : centerPrefix 512 = [
true,true,false,true,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,false,false,true,true,true,false,true,false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,true,false,true,true,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,false,true,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,false,false,true,true,true,true,true,false,true,true,true,false,true,false,false,true,true,true,false,false,false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true,true,true,true,true,true,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,false,false,false,true,false,true,true,false,false,false,true,true,false,true,true,false,false,false,true,true,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,false,true,true,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,false,false,false,true,true,true,true,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false] := by
  decide

/-- Certified version stated directly for the conceptual spacetime `X`. -/
theorem X_center_prefix_256_eq :
    List.ofFn (fun t : Fin 256 => X t.val 0) = centerPrefix 256 := by
  rw [← centerPrefix_eq_X]

theorem X_center_prefix_512_eq :
    List.ofFn (fun t : Fin 512 => X t.val 0) = centerPrefix 512 := by
  rw [← centerPrefix_eq_X]

end Rule30Seed

namespace Rule30Seed

theorem finite_eventually_periodic {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (a : α) :
    ∃ p N : Nat, 0 < p ∧ ∀ t ≥ N, f^[t + p] a = f^[t] a := by
  let n := Fintype.card α
  have hcard : Fintype.card α < Fintype.card (Fin (n + 1)) := by simp [n]
  obtain ⟨x, y, hxy, hfeq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => f^[k.val] a) hcard
  have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · refine ⟨y.val - x.val, x.val, by omega, ?_⟩
    intro t ht
    have hx : f^[x.val] a = f^[x.val + (y.val - x.val)] a := by
      have hxyv : x.val + (y.val - x.val) = y.val := by omega
      rw [hxyv]; exact hfeq
    calc
      f^[t + (y.val - x.val)] a
          = f^[t - x.val + (x.val + (y.val - x.val))] a := by congr 1; omega
      _ = f^[t - x.val] (f^[x.val + (y.val - x.val)] a) := by rw [Function.iterate_add_apply]
      _ = f^[t - x.val] (f^[x.val] a) := by rw [hx]
      _ = f^[t - x.val + x.val] a := by rw [Function.iterate_add_apply]
      _ = f^[t] a := by congr 1; omega
  · refine ⟨x.val - y.val, y.val, by omega, ?_⟩
    intro t ht
    have hy : f^[y.val] a = f^[y.val + (x.val - y.val)] a := by
      have hyv : y.val + (x.val - y.val) = x.val := by omega
      rw [hyv]; exact hfeq.symm
    calc
      f^[t + (x.val - y.val)] a
          = f^[t - y.val + (y.val + (x.val - y.val))] a := by congr 1; omega
      _ = f^[t - y.val] (f^[y.val + (x.val - y.val)] a) := by rw [Function.iterate_add_apply]
      _ = f^[t - y.val] (f^[y.val] a) := by rw [hy]
      _ = f^[t - y.val + y.val] a := by rw [Function.iterate_add_apply]
      _ = f^[t] a := by congr 1; omega

def stateR (D t : Nat) : Fin (D + 1) → Bool := fun i => R i.val t

def nextR (D : Nat) (v : Fin (D + 1) → Bool) (i : Fin (D + 1)) : Bool :=
  if h0 : i.val = 0 then true
  else if h1 : i.val = 1 then ! (v i)
  else F (v i) (v ⟨i.val - 1, by omega⟩) (v ⟨i.val - 2, by omega⟩)

theorem stateR_succ (D t : Nat) : stateR D (t + 1) = nextR D (stateR D t) := by
  funext i
  change R i.val (t + 1) = nextR D (stateR D t) i
  unfold nextR
  by_cases h0 : i.val = 0
  · simp [h0, R_zero]
  · by_cases h1 : i.val = 1
    · simp [h1, R_one_step, stateR]
    · have h2 : 2 ≤ i.val := by omega
      have step := R_step i.val t h2
      simp [h0, h1, step, stateR]

def stateL (W t : Nat) : Fin (W + 1) → Bool := fun i => D i.val t

def nextL (W : Nat) (v : Fin (W + 1) → Bool) (i : Fin (W + 1)) : Bool :=
  if h0 : i.val = 0 then true
  else if h1 : i.val = 1 then true
  else F (v ⟨i.val - 2, by omega⟩) (v ⟨i.val - 1, by omega⟩) (v i)

theorem stateL_succ (W t : Nat) : stateL W (t + 1) = nextL W (stateL W t) := by
  funext i
  change D i.val (t + 1) = nextL W (stateL W t) i
  unfold nextL
  by_cases h0 : i.val = 0
  · simp [h0, D_zero]
  · by_cases h1 : i.val = 1
    · have hi : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi]
      simp [D_one_step]
    · have h2 : 2 ≤ i.val := by omega
      have step := D_step i.val t h2
      simp [h0, h1, step, stateL]

end Rule30Seed

namespace Rule30Seed

theorem stateR_eq_iterate (D t : Nat) :
    stateR D t = (nextR D)^[t] (stateR D 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [stateR_succ, ih]
      exact (Function.iterate_succ_apply' (nextR D) t (stateR D 0)).symm

theorem stateL_eq_iterate (W t : Nat) :
    stateL W t = (nextL W)^[t] (stateL W 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [stateL_succ, ih]
      exact (Function.iterate_succ_apply' (nextL W) t (stateL W 0)).symm

/-- Eventual periodicity of every right-boundary diagonal `t ↦ x(t,t-d)`. -/
theorem R_eventually_periodic (d : Nat) :
    ∃ p N : Nat, 0 < p ∧ ∀ t ≥ N, R d (t + p) = R d t := by
  obtain ⟨p, N, hp, hper⟩ := finite_eventually_periodic (nextR d) (stateR d 0)
  refine ⟨p, N, hp, ?_⟩
  intro t ht
  have h := congrFun (hper t ht) ⟨d, by omega⟩
  rw [← stateR_eq_iterate d (t + p), ← stateR_eq_iterate d t] at h
  simpa [stateR] using h

/-- Eventual periodicity of every left-boundary diagonal `t ↦ x(t,-t+d)`. -/
theorem D_eventually_periodic (d : Nat) :
    ∃ p N : Nat, 0 < p ∧ ∀ t ≥ N, D d (t + p) = D d t := by
  obtain ⟨p, N, hp, hper⟩ := finite_eventually_periodic (nextL d) (stateL d 0)
  refine ⟨p, N, hp, ?_⟩
  intro t ht
  have h := congrFun (hper t ht) ⟨d, by omega⟩
  rw [← stateL_eq_iterate d (t + p), ← stateL_eq_iterate d t] at h
  simpa [stateL] using h

end Rule30Seed

namespace Rule30Seed

theorem stateR_period_of_iterate (d P : Nat)
    (h : (nextR d)^[P] (stateR d 0) = stateR d 0) :
    ∀ t : Nat, R d (t + P) = R d t := by
  intro t
  have hs : stateR d (t + P) = stateR d t := by
    rw [stateR_eq_iterate d (t + P), stateR_eq_iterate d t, Function.iterate_add_apply, h]
  exact congrFun hs ⟨d, by omega⟩

theorem R_period_1_1 : ∀ t, R 0 (t + 1) = R 0 t :=
  stateR_period_of_iterate 0 1 (by decide)
theorem R_period_2_2 : ∀ t, R 1 (t + 2) = R 1 t :=
  stateR_period_of_iterate 1 2 (by decide)
theorem R_period_3_4 : ∀ t, R 3 (t + 4) = R 3 t :=
  stateR_period_of_iterate 3 4 (by decide)
theorem R_period_4_8 : ∀ t, R 4 (t + 8) = R 4 t :=
  stateR_period_of_iterate 4 8 (by decide)
theorem R_period_6_16 : ∀ t, R 6 (t + 16) = R 6 t :=
  stateR_period_of_iterate 6 16 (by decide)
theorem R_period_8_32 : ∀ t, R 8 (t + 32) = R 8 t :=
  stateR_period_of_iterate 8 32 (by decide)

end Rule30Seed

open scoped BigOperators Topology

namespace Rule30Seed

/-- The mean of the first `M` bits of a binary sequence. -/
noncomputable def avg (a : Nat → Bool) (M : Nat) : ℝ :=
  (∑ i ∈ Finset.range M, if a i then (1 : ℝ) else 0) / (M : ℝ)

/-- Extend a finite word of length `N` by a constant tail `b`. -/
def extendTail (N : Nat) (w : Fin N → Bool) (b : Bool) : Nat → Bool :=
  fun i => if h : i < N then w ⟨i, h⟩ else b

theorem extendTail_prefix (N : Nat) (w : Fin N → Bool) (b : Bool) (i : Nat) (hi : i < N) :
    extendTail N w b i = w ⟨i, hi⟩ := by
  simp [extendTail, hi]

theorem extendTail_false_tail (N : Nat) (w : Fin N → Bool) :
    ∀ i ≥ N, extendTail N w false i = false := by
  intro i hi
  simp [extendTail, show ¬ i < N by omega]

theorem extendTail_true_tail (N : Nat) (w : Fin N → Bool) :
    ∀ i ≥ N, extendTail N w true i = true := by
  intro i hi
  simp [extendTail, show ¬ i < N by omega]

theorem avg_eventually_false (a : Nat → Bool) (N : Nat) (h : ∀ i ≥ N, a i = false) :
    Filter.Tendsto (fun M => avg a M) Filter.atTop (𝓝 0) := by
  let C : ℝ := ∑ i ∈ Finset.range N, if a i then (1 : ℝ) else 0
  have hcons : ∀ M ≥ N, avg a M = C / (M : ℝ) := by
    intro M hM
    unfold avg
    congr 1
    have hsplit : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
      ext i; simp; omega
    rw [hsplit, Finset.sum_union]
    · have hzero : ∑ i ∈ Finset.Ico N M, (if a i then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [h i hi.1]
        simp
      rw [hzero, add_zero]
    · apply Finset.disjoint_left.mpr
      intro i hi hico
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Ico] at hico
      omega
  have ht : Filter.Tendsto (fun M : Nat => C / (M : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  exact (hcons M hM).symm

theorem avg_eventually_true (a : Nat → Bool) (N : Nat) (h : ∀ i ≥ N, a i = true) :
    Filter.Tendsto (fun M => avg a M) Filter.atTop (𝓝 1) := by
  let C : ℝ := ∑ i ∈ Finset.range N, if a i then (1 : ℝ) else 0
  have hcons : ∀ M ≥ N + 1, avg a M = 1 + (C - (N : ℝ)) / (M : ℝ) := by
    intro M hM
    unfold avg
    have hsplit : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
      ext i; simp; omega
    have hsum : ∑ i ∈ Finset.range M, (if a i then (1 : ℝ) else 0)
        = C + ((M - N : Nat) : ℝ) := by
      rw [hsplit, Finset.sum_union]
      · have hone : ∑ i ∈ Finset.Ico N M, (if a i then (1 : ℝ) else 0) = ((M - N : Nat) : ℝ) := by
          have : ∀ i ∈ Finset.Ico N M, (if a i then (1 : ℝ) else 0) = (1 : ℝ) := by
            intro i hi
            rw [Finset.mem_Ico] at hi
            rw [h i hi.1]
            simp
          rw [Finset.sum_congr rfl this]
          rw [Finset.sum_const, Nat.card_Ico]
          simp
        rw [hone]
      · apply Finset.disjoint_left.mpr
        intro i hi hico
        rw [Finset.mem_range] at hi
        rw [Finset.mem_Ico] at hico
        omega
    have hMN : ((M - N : Nat) : ℝ) = (M : ℝ) - (N : ℝ) := by
      rw [Nat.cast_sub (by omega : N ≤ M)]
    have hMpos : (M : ℝ) ≠ 0 := by
      have hM0 : 0 < M := by omega
      exact_mod_cast (ne_of_gt hM0)
    rw [hsum, hMN]
    field_simp [hMpos]
    ring
  have ht : Filter.Tendsto (fun M : Nat => 1 + (C - (N : ℝ)) / (M : ℝ)) Filter.atTop (𝓝 (1 + 0)) := by
    refine Filter.Tendsto.const_add 1 ?_
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (C - (N : ℝ)))
  simpa using ht.congr' (by
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with M hM
    exact (hcons M hM).symm)

/-- Any finite prefix has extensions with different natural densities (0 and 1).
Hence a finite computation cannot settle a limit-density question such as Q1. -/
theorem finite_prefix_density_ambiguous (N : Nat) (w : Fin N → Bool) :
    (∀ i < N, extendTail N w false i = extendTail N w true i) ∧
    Filter.Tendsto (fun M => avg (extendTail N w false) M) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun M => avg (extendTail N w true) M) Filter.atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [extendTail_prefix N w false i hi, extendTail_prefix N w true i hi]
  · exact avg_eventually_false _ N (extendTail_false_tail N w)
  · exact avg_eventually_true _ N (extendTail_true_tail N w)

end Rule30Seed

/-! ### Axiom audit: every theorem above uses only standard axioms -/
#print axioms Rule30Seed.X_pos_gt
#print axioms Rule30Seed.X_neg_lt
#print axioms Rule30Seed.X_right_edge
#print axioms Rule30Seed.X_left_edge
#print axioms Rule30Seed.R_zero
#print axioms Rule30Seed.R_one_step
#print axioms Rule30Seed.R_step
#print axioms Rule30Seed.D_zero
#print axioms Rule30Seed.D_one_zero
#print axioms Rule30Seed.D_one_step
#print axioms Rule30Seed.D_step
#print axioms Rule30Seed.iterMask_succ
#print axioms Rule30Seed.stepMask_testBit_succ
#print axioms Rule30Seed.one_shiftLeft_testBit
#print axioms Rule30Seed.iterMask_testBit_window
#print axioms Rule30Seed.center_eq_X
#print axioms Rule30Seed.centerPrefix_eq_X
#print axioms Rule30Seed.centerPrefix_256_eq
#print axioms Rule30Seed.centerPrefix_512_eq
#print axioms Rule30Seed.X_center_prefix_256_eq
#print axioms Rule30Seed.X_center_prefix_512_eq
#print axioms Rule30Seed.finite_eventually_periodic
#print axioms Rule30Seed.stateR_succ
#print axioms Rule30Seed.stateL_succ
#print axioms Rule30Seed.stateR_eq_iterate
#print axioms Rule30Seed.stateL_eq_iterate
#print axioms Rule30Seed.R_eventually_periodic
#print axioms Rule30Seed.D_eventually_periodic
#print axioms Rule30Seed.stateR_period_of_iterate
#print axioms Rule30Seed.R_period_1_1
#print axioms Rule30Seed.R_period_2_2
#print axioms Rule30Seed.R_period_3_4
#print axioms Rule30Seed.R_period_4_8
#print axioms Rule30Seed.R_period_6_16
#print axioms Rule30Seed.R_period_8_32
#print axioms Rule30Seed.extendTail_prefix
#print axioms Rule30Seed.extendTail_false_tail
#print axioms Rule30Seed.extendTail_true_tail
#print axioms Rule30Seed.avg_eventually_false
#print axioms Rule30Seed.avg_eventually_true
#print axioms Rule30Seed.finite_prefix_density_ambiguous
#print axioms Rule30Seed.F_false_false_false
#print axioms Rule30Seed.F_false_false_true
#print axioms Rule30Seed.F_true_false_false
#print axioms Rule30Seed.F_false_true
