import Mathlib

namespace Rule30

/-- Elementary Rule 30 local rule: left XOR (center OR right). -/
def F (l c r : Bool) : Bool := xor l (c || r)

/-- One synchronous update of a bi-infinite configuration. -/
def updateZ (x : ℤ → Bool) : ℤ → Bool :=
  fun n => F (x (n - 1)) (x n) (x (n + 1))

lemma F_true_center (l r : Bool) : F l true r = !l := by
  cases l <;> rfl

lemma F_false_center (l r : Bool) : F l false r = xor l r := by
  cases l <;> cases r <;> rfl

lemma fixed_left_of_true {x : ℤ → Bool} (h : updateZ x = x)
    {n : ℤ} (hn : x n = true) : x (n - 1) = false := by
  have hh := congrFun h n
  simp only [updateZ, hn, F_true_center] at hh
  cases hleft : x (n - 1) <;> simp [hleft] at hh ⊢

lemma fixed_right_of_true {x : ℤ → Bool} (h : updateZ x = x)
    {n : ℤ} (hn : x n = true) : x (n + 1) = false := by
  cases hnext : x (n + 1)
  · rfl
  · have hleft := fixed_left_of_true h hnext
    have hnf : x n = false := by simpa using hleft
    rw [hn] at hnf
    cases hnf

lemma fixed_neighbors_of_false {x : ℤ → Bool} (h : updateZ x = x)
    {n : ℤ} (hn : x n = false) : x (n - 1) = x (n + 1) := by
  have hh := congrFun h n
  simp only [updateZ, hn, F_false_center] at hh
  cases hl : x (n - 1) <;> cases hr : x (n + 1) <;> simp [hl, hr] at hh ⊢

lemma fixed_eq_add_two {x : ℤ → Bool} (h : updateZ x = x) (n : ℤ) :
    x (n + 2) = x n := by
  cases hn : x n
  · cases hnp1 : x (n + 1)
    · have hne := fixed_neighbors_of_false h hnp1
      have h1 : (n + 1) - 1 = n := by omega
      have h2 : (n + 1) + 1 = n + 2 := by omega
      rw [h1, h2] at hne
      exact hne.symm.trans hn
    · have hr := fixed_right_of_true h hnp1
      have h1 : (n + 1) + 1 = n + 2 := by omega
      rw [h1] at hr
      simp [hr]
  · have hnp1 := fixed_right_of_true h hn
    have hne := fixed_neighbors_of_false h hnp1
    have h1 : (n + 1) - 1 = n := by omega
    have h2 : (n + 1) + 1 = n + 2 := by omega
    rw [h1, h2] at hne
    rw [← hne, hn]

-- use omega_norm? maybe nonexistent; test later


lemma fixed_even_eq {x : ℤ → Bool} (h : updateZ x = x) (m : ℤ) :
    x (2 * m) = x 0 := by
  have hper : Function.Periodic x (2 : ℤ) := fun n => fixed_eq_add_two h n
  have hh := (hper.zsmul m) 0
  simpa [zsmul_eq_mul, mul_comm] using hh

lemma fixed_odd_eq {x : ℤ → Bool} (h : updateZ x = x) (m : ℤ) :
    x (2 * m + 1) = x 1 := by
  have hper : Function.Periodic x (2 : ℤ) := fun n => fixed_eq_add_two h n
  have hh := (hper.const_add 1).zsmul m 0
  simpa [zsmul_eq_mul, mul_comm, add_assoc, add_comm, add_left_comm] using hh

/-- Every bi-infinite fixed configuration of Rule 30 is either all zero, or an
alternating checkerboard (with either spatial phase). -/
theorem fixed_point_dichotomy {x : ℤ → Bool} (h : updateZ x = x) :
    (∀ n, x n = false) ∨
      ∃ a : Bool, (∀ m : ℤ, x (2 * m) = a) ∧
        (∀ m : ℤ, x (2 * m + 1) = !a) := by
  by_cases hx0 : x 0 = true
  · have hx1 : x 1 = false := by
      simpa using fixed_right_of_true h hx0
    refine Or.inr ⟨true, ?_, ?_⟩
    · intro m
      rw [fixed_even_eq h m, hx0]
    · intro m
      rw [fixed_odd_eq h m, hx1]
      rfl
  · have hx0f : x 0 = false := by cases hx0' : x 0 <;> simp_all
    by_cases hx1 : x 1 = true
    · refine Or.inr ⟨false, ?_, ?_⟩
      · intro m
        rw [fixed_even_eq h m, hx0f]
      · intro m
        rw [fixed_odd_eq h m, hx1]
        rfl
    · have hx1f : x 1 = false := by cases hx1' : x 1 <;> simp_all
      left
      intro n
      obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
      · rw [hk, fixed_even_eq h k, hx0f]
      · rw [hk, fixed_odd_eq h k, hx1f]

/-- `n` is the leftmost position carrying a 1. -/
def Leftmost (x : ℤ → Bool) (n : ℤ) : Prop :=
  x n = true ∧ ∀ m : ℤ, m < n → x m = false

/-- A row is left-bounded below if it vanishes sufficiently far to the left. -/
def LeftBounded (x : ℤ → Bool) : Prop :=
  ∃ B : ℤ, ∀ m : ℤ, m ≤ B → x m = false

/-- A row has finite spatial support (bounded in both directions). -/
def FiniteSupport (x : ℤ → Bool) : Prop :=
  ∃ B C : ℤ, ∀ n : ℤ, n < B ∨ C < n → x n = false

lemma finiteSupport_leftBounded {x : ℤ → Bool} (h : FiniteSupport x) : LeftBounded x := by
  obtain ⟨B, C, hBC⟩ := h
  exact ⟨B - 1, fun m hm => hBC m (Or.inl (by omega))⟩

lemma update_leftmost {x : ℤ → Bool} {n : ℤ} (h : Leftmost x n) :
    Leftmost (updateZ x) (n - 1) := by
  constructor
  · have hnm2' : x ((n - 1) - 1) = false := h.2 ((n - 1) - 1) (by omega)
    have hnm1 : x (n - 1) = false := h.2 (n - 1) (by omega)
    simp [updateZ, F, h.1, hnm1, hnm2']
  · intro m hm
    have hm_lt : m < n := by omega
    have hm1_lt : m + 1 < n := by omega
    have hmm1_lt : m - 1 < n := by omega
    have hxm : x m = false := h.2 m hm_lt
    have hxm1 : x (m + 1) = false := h.2 (m + 1) hm1_lt
    have hxmm1 : x (m - 1) = false := h.2 (m - 1) hmm1_lt
    simp [updateZ, F, hxm, hxm1, hxmm1]

lemma update_iterate_leftmost {x : ℤ → Bool} {n : ℤ} (h : Leftmost x n) :
    ∀ t : ℕ, Leftmost (updateZ^[t] x) (n - (t : ℤ)) := by
  intro t
  induction t with
  | zero =>
      simpa using h
  | succ t ih =>
      have ih' := update_leftmost ih
      have iters : updateZ^[t + 1] x = updateZ (updateZ^[t] x) := by
        rw [Function.iterate_succ_apply']
      rw [iters]
      convert ih' using 1
      omega

lemma exists_leftmost_of_leftBounded_nonzero {x : ℤ → Bool}
    (hB : LeftBounded x) (hnz : ∃ k : ℤ, x k = true) :
    ∃ n : ℤ, Leftmost x n := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨k, hk⟩ := hnz
  have hBk : B < k := by
    by_contra hle
    have hk_le : k ≤ B := by omega
    have hkf := hB k hk_le
    rw [hk] at hkf
    cases hkf
  let P : ℕ → Prop := fun j => x (B + 1 + (j : ℤ)) = true
  have hP : ∃ j, P j := by
    let j0 : ℕ := (k - (B + 1)).toNat
    refine ⟨j0, ?_⟩
    dsimp [P, j0]
    have hnonneg : 0 ≤ k - (B + 1) := by omega
    rw [Int.toNat_of_nonneg hnonneg]
    have : B + 1 + (k - (B + 1)) = k := by omega
    rw [this]
    exact hk
  let jstar := Nat.find hP
  have hjstar_spec : P jstar := Nat.find_spec hP
  refine ⟨B + 1 + (jstar : ℤ), ?_, ?_⟩
  · exact hjstar_spec
  · intro m hm
    by_cases hmB : m ≤ B
    · exact hB m hmB
    · have hBm_lt : B < m := by omega
      let jm : ℕ := (m - (B + 1)).toNat
      have hjm_cast : (jm : ℤ) = m - (B + 1) := by
        dsimp [jm]
        exact Int.toNat_of_nonneg (by omega)
      have hm_eq : B + 1 + (jm : ℤ) = m := by omega
      have hjm_lt : jm < jstar := by
        have : B + 1 + (jm : ℤ) < B + 1 + (jstar : ℤ) := by omega
        omega
      have hnot : ¬ P jm := Nat.find_min hP hjm_lt
      have hxm_ne : x m ≠ true := by
        simpa [P, hm_eq] using hnot
      cases hval : x m
      · rfl
      · exact False.elim (hxm_ne hval)

/-- A periodic orbit cannot have a nonzero left-bounded row; in particular no
nonzero finite-support configuration can be periodic. -/
theorem periodic_leftBounded_eq_zero {x : ℤ → Bool} {T : ℕ} (hT : 0 < T)
    (hper : updateZ^[T] x = x) (hB : LeftBounded x) :
    ∀ n : ℤ, x n = false := by
  classical
  by_contra hne
  have hnz : ∃ k : ℤ, x k = true := by
    by_contra hnz
    apply hne
    intro n
    have hnf : x n ≠ true := by
      intro hnt
      exact hnz ⟨n, hnt⟩
    cases hval : x n
    · rfl
    · exact False.elim (hnf hval)
  obtain ⟨n, hleft⟩ := exists_leftmost_of_leftBounded_nonzero hB hnz
  have hit := update_iterate_leftmost (x := x) (n := n) hleft T
  have htrue : x (n - (T : ℤ)) = true := by
    have := hit.1
    rw [hper] at this
    exact this
  have hlt : n - (T : ℤ) < n := by
    exact sub_lt_self n (by exact_mod_cast hT)
  have hfalse : x (n - (T : ℤ)) = false := hleft.2 (n - (T : ℤ)) hlt
  rw [htrue] at hfalse
  cases hfalse

theorem finiteSupport_periodic_eq_zero {x : ℤ → Bool} {T : ℕ} (hT : 0 < T)
    (hper : updateZ^[T] x = x) (hf : FiniteSupport x) :
    ∀ n : ℤ, x n = false :=
  periodic_leftBounded_eq_zero hT hper (finiteSupport_leftBounded hf)

/-- The leftmost 1 of a nonzero finite-support row marches left forever. -/
theorem finiteSupport_left_front_unbounded {x : ℤ → Bool} (hf : FiniteSupport x)
    (hnz : ∃ k : ℤ, x k = true) :
    ∀ M : ℤ, ∃ t : ℕ, ∃ n : ℤ, n < M ∧ (updateZ^[t] x) n = true := by
  obtain ⟨n0, hleft⟩ :=
    exists_leftmost_of_leftBounded_nonzero (finiteSupport_leftBounded hf) hnz
  intro M
  by_cases hM : M ≤ n0
  · let t : ℕ := (n0 - M + 1).toNat
    refine ⟨t, n0 - (t : ℤ), ?_, ?_⟩
    · have hnonneg : 0 ≤ n0 - M + 1 := by omega
      have ht : (t : ℤ) = n0 - M + 1 := by
        dsimp [t]
        exact Int.toNat_of_nonneg hnonneg
      omega
    · exact (update_iterate_leftmost (x := x) (n := n0) hleft t).1
  · have hlt : n0 < M := by omega
    exact ⟨0, n0, hlt, by simpa using hleft.1⟩


/-- Ring update on a spatially periodic configuration of period `p`. -/
def updateMod (p : ℕ) [NeZero p] (x : ZMod p → Bool) : ZMod p → Bool :=
  fun i => F (x (i - 1)) (x i) (x (i + 1))

/-- Embed a spatially `p`-periodic ring configuration into a bi-infinite row. -/
def liftMod (p : ℕ) [NeZero p] (x : ZMod p → Bool) : ℤ → Bool :=
  fun n => x (n : ZMod p)

lemma liftMod_update (p : ℕ) [NeZero p] (x : ZMod p → Bool) :
    updateZ (liftMod p x) = liftMod p (updateMod p x) := by
  funext n
  simp [updateZ, updateMod, liftMod, F]

def pat12a : ZMod 12 → Bool := fun i =>
  [false, false, false, true, false, false, true, true, true, true, true, false].getD i.val false

def pat12b : ZMod 12 → Bool := fun i =>
  [false, false, true, true, true, true, true, false, false, false, false, true].getD i.val false

def pat12c : ZMod 12 → Bool := fun i =>
  [true, true, true, false, false, false, false, true, false, false, true, true].getD i.val false

lemma updateMod12_a : updateMod 12 pat12a = pat12b := by decide
lemma updateMod12_b : updateMod 12 pat12b = pat12c := by decide
lemma updateMod12_c : updateMod 12 pat12c = pat12a := by decide

lemma liftMod_iterate_update (p : ℕ) [NeZero p] (x : ZMod p → Bool) (t : ℕ) :
    updateZ^[t] (liftMod p x) = liftMod p ((updateMod p)^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, liftMod_update]

lemma updateMod12_pow3 : (updateMod 12)^[3] pat12a = pat12a := by decide

lemma ring12_period3 :
    updateZ^[3] (liftMod 12 pat12a) = liftMod 12 pat12a := by
  rw [liftMod_iterate_update, updateMod12_pow3]

lemma ring12_center_trace_first3 :
    (liftMod 12 pat12a) 0 = false ∧
    (updateZ (liftMod 12 pat12a)) 0 = false ∧
    (updateZ^[2] (liftMod 12 pat12a)) 0 = true := by
  decide

lemma ring12_W1_trace_first3 :
    (liftMod 12 pat12a) (-1) = false ∧
    (updateZ (liftMod 12 pat12a)) (-1) = true ∧
    (updateZ^[2] (liftMod 12 pat12a)) (-1) = true := by
  decide

/-- A second full period-12 configuration (a spatial translation of the same
space-time orbit) whose center trace is still `(001)^∞`, but whose `W1`
trace is `(001)^∞` rather than `(011)^∞`. -/
def pat12a' : ZMod 12 → Bool := fun i =>
  [false, false, true, false, false, true, true, true, true, true, false, false].getD i.val false

lemma updateMod12_a' : updateMod 12 pat12a' = fun i =>
  [false, true, true, true, true, true, false, false, false, false, true, false].getD i.val false := by
  decide

def pat12b' : ZMod 12 → Bool := fun i =>
  [false, true, true, true, true, true, false, false, false, false, true, false].getD i.val false

def pat12c' : ZMod 12 → Bool := fun i =>
  [true, true, false, false, false, false, true, false, false, true, true, true].getD i.val false

lemma updateMod12_b' : updateMod 12 pat12b' = pat12c' := by decide
lemma updateMod12_c' : updateMod 12 pat12c' = pat12a' := by decide
lemma updateMod12_pow3' : (updateMod 12)^[3] pat12a' = pat12a' := by decide

lemma ring12'_period3 :
    updateZ^[3] (liftMod 12 pat12a') = liftMod 12 pat12a' := by
  rw [liftMod_iterate_update, updateMod12_pow3']

lemma ring12'_center_trace_first3 :
    (liftMod 12 pat12a') 0 = false ∧
    (updateZ (liftMod 12 pat12a')) 0 = false ∧
    (updateZ^[2] (liftMod 12 pat12a')) 0 = true := by
  decide

lemma ring12'_W1_trace_first3 :
    (liftMod 12 pat12a') (-1) = false ∧
    (updateZ (liftMod 12 pat12a')) (-1) = false ∧
    (updateZ^[2] (liftMod 12 pat12a')) (-1) = true := by
  decide

lemma zero_fixed : updateZ (fun _ => false) = fun _ => false := by
  funext n
  rfl

/-- The alternating checkerboard fixed configurations. -/
def checker (a : Bool) (n : ℤ) : Bool :=
  if n % 2 = 0 then a else !a

lemma checker_fixed (a : Bool) : updateZ (checker a) = checker a := by
  funext n
  have h1 : (n - 1) % 2 = if n % 2 = 0 then 1 else 0 := by omega
  have h2 : (n + 1) % 2 = if n % 2 = 0 then 1 else 0 := by omega
  by_cases hn : n % 2 = 0
  · simp [updateZ, checker, F, h1, h2, hn]
  · have hn1 : n % 2 = 1 := by omega
    simp [updateZ, checker, F, h1, h2, hn1]

/-- At block phases `t = 3m`, the two full period-12 orbits occupy the stated
`S2` SCC1 west states (nearest-to-farthest bits `W1,...,W7`). -/
lemma ring12_west7_in_SCC1 :
    ([ (liftMod 12 pat12a) (-1), (liftMod 12 pat12a) (-2),
       (liftMod 12 pat12a) (-3), (liftMod 12 pat12a) (-4),
       (liftMod 12 pat12a) (-5), (liftMod 12 pat12a) (-6),
       (liftMod 12 pat12a) (-7)] =
      [false, true, true, true, true, true, false]) ∧
    ([ (liftMod 12 pat12a') (-1), (liftMod 12 pat12a') (-2),
       (liftMod 12 pat12a') (-3), (liftMod 12 pat12a') (-4),
       (liftMod 12 pat12a') (-5), (liftMod 12 pat12a') (-6),
       (liftMod 12 pat12a') (-7)] =
      [false, false, true, true, true, true, true]) := by
  decide

lemma iterate_mul_three_eq_self {α : Type*} (f : α → α) {X : α}
    (h : f^[3] X = X) (m : ℕ) : f^[3 * m] X = X := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

lemma ring12_block_phase_repeat (m : ℕ) :
    updateZ^[3 * m] (liftMod 12 pat12a) = liftMod 12 pat12a :=
  iterate_mul_three_eq_self updateZ ring12_period3 m

lemma ring12'_block_phase_repeat (m : ℕ) :
    updateZ^[3 * m] (liftMod 12 pat12a') = liftMod 12 pat12a' :=
  iterate_mul_three_eq_self updateZ ring12'_period3 m


lemma iterate_mod_three_eq {α : Type*} (f : α → α) {X : α}
    (h : f^[3] X = X) (t : ℕ) : f^[t] X = f^[t % 3] X := by
  have hq := iterate_mul_three_eq_self f h
  have ht : 3 * (t / 3) + t % 3 = t := Nat.div_add_mod t 3
  calc
    f^[t] X = f^[3 * (t / 3) + t % 3] X := by rw [ht]
    _ = f^[t % 3 + 3 * (t / 3)] X := by rw [Nat.add_comm]
    _ = f^[t % 3] (f^[3 * (t / 3)] X) := Function.iterate_add_apply (f := f) (m := t % 3) (n := 3 * (t / 3)) X
    _ = f^[t % 3] X := by rw [hq (t / 3)]

lemma ring12_center_trace (t : ℕ) :
    (updateZ^[t] (liftMod 12 pat12a)) 0 = (if t % 3 = 2 then true else false) := by
  rw [iterate_mod_three_eq updateZ ring12_period3 t]
  have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
  interval_cases hm : t % 3 <;> simp_all [ring12_center_trace_first3]

lemma ring12_W1_trace (t : ℕ) :
    (updateZ^[t] (liftMod 12 pat12a)) (-1) = (if t % 3 = 0 then false else true) := by
  rw [iterate_mod_three_eq updateZ ring12_period3 t]
  have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
  interval_cases hm : t % 3 <;> simp_all [ring12_W1_trace_first3]

lemma ring12'_center_trace (t : ℕ) :
    (updateZ^[t] (liftMod 12 pat12a')) 0 = (if t % 3 = 2 then true else false) := by
  rw [iterate_mod_three_eq updateZ ring12'_period3 t]
  have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
  interval_cases hm : t % 3 <;> simp_all [ring12'_center_trace_first3]

lemma ring12'_W1_trace (t : ℕ) :
    (updateZ^[t] (liftMod 12 pat12a')) (-1) = (if t % 3 = 2 then true else false) := by
  rw [iterate_mod_three_eq updateZ ring12'_period3 t]
  have hlt : t % 3 < 3 := Nat.mod_lt t (by decide)
  interval_cases hm : t % 3 <;> simp_all [ring12'_W1_trace_first3]

end Rule30

#print axioms Rule30.F_true_center
#print axioms Rule30.F_false_center
#print axioms Rule30.fixed_left_of_true
#print axioms Rule30.fixed_right_of_true
#print axioms Rule30.fixed_neighbors_of_false
#print axioms Rule30.fixed_eq_add_two
#print axioms Rule30.fixed_even_eq
#print axioms Rule30.fixed_odd_eq
#print axioms Rule30.fixed_point_dichotomy
#print axioms Rule30.finiteSupport_leftBounded
#print axioms Rule30.update_leftmost
#print axioms Rule30.update_iterate_leftmost
#print axioms Rule30.exists_leftmost_of_leftBounded_nonzero
#print axioms Rule30.periodic_leftBounded_eq_zero
#print axioms Rule30.finiteSupport_periodic_eq_zero
#print axioms Rule30.finiteSupport_left_front_unbounded
#print axioms Rule30.liftMod_update
#print axioms Rule30.updateMod12_a
#print axioms Rule30.updateMod12_b
#print axioms Rule30.updateMod12_c
#print axioms Rule30.liftMod_iterate_update
#print axioms Rule30.updateMod12_pow3
#print axioms Rule30.ring12_period3
#print axioms Rule30.ring12_center_trace_first3
#print axioms Rule30.ring12_W1_trace_first3
#print axioms Rule30.updateMod12_a'
#print axioms Rule30.updateMod12_b'
#print axioms Rule30.updateMod12_c'
#print axioms Rule30.updateMod12_pow3'
#print axioms Rule30.ring12'_period3
#print axioms Rule30.ring12'_center_trace_first3
#print axioms Rule30.ring12'_W1_trace_first3
#print axioms Rule30.zero_fixed
#print axioms Rule30.iterate_mul_three_eq_self
#print axioms Rule30.iterate_mod_three_eq
#print axioms Rule30.ring12_center_trace
#print axioms Rule30.ring12_W1_trace
#print axioms Rule30.ring12'_center_trace
#print axioms Rule30.ring12'_W1_trace
#print axioms Rule30.ring12_block_phase_repeat
#print axioms Rule30.ring12'_block_phase_repeat
#print axioms Rule30.ring12_west7_in_SCC1
#print axioms Rule30.checker_fixed
