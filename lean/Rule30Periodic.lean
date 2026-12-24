import Mathlib

/-!
# Exact periodic Rule 30 orbits

All search is outside the logic.  The theorems below quantify over integer
space-time coordinates.  Only local rules on finite residue tables are checked
by `decide`.  The examples are not the single-black-cell orbit of Q1.
-/

def rule30 (l c r : Bool) : Bool := xor l (c || r)

/-- The all-zero, finite-support orbit. -/
def zeroOrbit (_t _i : ℤ) : Bool := false

theorem zeroOrbit_step (t i : ℤ) :
    zeroOrbit (t + 1) i = rule30 (zeroOrbit t (i - 1)) (zeroOrbit t i)
      (zeroOrbit t (i + 1)) := by
  rfl

/-- The alternating row with a black cell at every even coordinate. -/
def altRow : ZMod 2 → Bool := ![true, false]

/-- This nonzero infinite row is fixed by Rule 30. -/
def altOrbit (_t : ℤ) (i : ℤ) : Bool := altRow (i : ZMod 2)

theorem altRow_fixed_all : ∀ i : ZMod 2,
    rule30 (altRow (i - 1)) (altRow i) (altRow (i + 1)) = altRow i := by
  decide

theorem altOrbit_step (t i : ℤ) :
    altOrbit (t + 1) i = rule30 (altOrbit t (i - 1)) (altOrbit t i)
      (altOrbit t (i + 1)) := by
  simpa only [altOrbit, Int.cast_sub, Int.cast_add, Int.cast_one] using
    (altRow_fixed_all (i : ZMod 2)).symm

theorem altOrbit_center (t : ℤ) : altOrbit t 0 = true := by
  rfl

theorem altOrbit_W1 (t : ℤ) : altOrbit t (-1) = false := by
  change altRow ((-1 : ℤ) : ZMod 2) = false
  decide

theorem altOrbit_E1 (t : ℤ) : altOrbit t 1 = false := by
  change altRow ((1 : ℤ) : ZMod 2) = false
  decide

theorem altOrbit_E2 (t : ℤ) : altOrbit t 2 = true := by
  rfl

/-- Convert a residue to a finite vector index. -/
def zmodFin {n : ℕ} [NeZero n] (i : ZMod n) : Fin n :=
  ⟨i.val, ZMod.val_lt i⟩

/-- Rows at times 0,1,2 modulo 3.  Vector index `i` is coordinate `i mod 12`.
The rows are 996, 1086, 3651 in the Python certificate. -/
def rowTable : Fin 3 → Fin 12 → Bool :=
  ![![false, false, true, false, false, true, true, true, true, true, false, false],
    ![false, true, true, true, true, true, false, false, false, false, true, false],
    ![true, true, false, false, false, false, true, false, false, true, true, true]]

def residueRow (t : ZMod 3) (i : ZMod 12) : Bool :=
  rowTable (zmodFin t) (zmodFin i)

/-- An infinite two-sided orbit obtained by lifting the residue rows. -/
def periodicOrbit (t i : ℤ) : Bool :=
  residueRow (t : ZMod 3) (i : ZMod 12)

theorem residueRow_step_all : ∀ (t : ZMod 3) (i : ZMod 12),
    rule30 (residueRow t (i - 1)) (residueRow t i) (residueRow t (i + 1)) =
      residueRow (t + 1) i := by
  decide

theorem periodicOrbit_step (t i : ℤ) :
    periodicOrbit (t + 1) i = rule30 (periodicOrbit t (i - 1))
      (periodicOrbit t i) (periodicOrbit t (i + 1)) := by
  simpa only [periodicOrbit, Int.cast_sub, Int.cast_add, Int.cast_one] using
    (residueRow_step_all (t : ZMod 3) (i : ZMod 12)).symm

theorem periodicOrbit_time_period (t i : ℤ) :
    periodicOrbit (t + 3) i = periodicOrbit t i := by
  simp only [periodicOrbit, Int.cast_add, Int.cast_ofNat]
  rw [show (3 : ZMod 3) = 0 by decide, add_zero]

theorem periodicOrbit_space_period (t i : ℤ) :
    periodicOrbit t (i + 12) = periodicOrbit t i := by
  simp only [periodicOrbit, Int.cast_add, Int.cast_ofNat]
  rw [show (12 : ZMod 12) = 0 by decide, add_zero]

theorem periodicOrbit_center_0 : periodicOrbit 0 0 = false := by
  rfl

theorem periodicOrbit_center_1 : periodicOrbit 1 0 = false := by
  rfl

theorem periodicOrbit_center_2 : periodicOrbit 2 0 = true := by
  rfl

def centerPattern (t : ZMod 3) : Bool := ![false, false, true] (zmodFin t)

theorem residueRow_center_all : ∀ t : ZMod 3,
    residueRow t 0 = centerPattern t := by
  decide

theorem residueRow_W1_all : ∀ t : ZMod 3,
    residueRow t (-1) = centerPattern t := by
  decide

/-- For every integer time, not just a finite replay, the center is 001 periodically. -/
theorem periodicOrbit_center_all (t : ℤ) :
    periodicOrbit t 0 = centerPattern (t : ZMod 3) := by
  exact residueRow_center_all (t : ZMod 3)

/-- In this spatial phase, W1 has the same 001 periodic pattern. -/
theorem periodicOrbit_W1_all (t : ℤ) :
    periodicOrbit t (-1) = centerPattern (t : ZMod 3) := by
  exact residueRow_W1_all (t : ZMod 3)

/-- The center is exactly the 001 repeat: phase zero. -/
theorem periodicOrbit_center_phase0 (k : ℤ) : periodicOrbit (3 * k) 0 = false := by
  have ht : ((3 * k : ℤ) : ZMod 3) = 0 := by
    simp only [Int.cast_mul, Int.cast_ofNat]
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul]
  change residueRow ((3 * k : ℤ) : ZMod 3) 0 = false
  rw [ht]
  rfl

/-- The center is exactly the 001 repeat: phase one. -/
theorem periodicOrbit_center_phase1 (k : ℤ) : periodicOrbit (3 * k + 1) 0 = false := by
  have ht : ((3 * k + 1 : ℤ) : ZMod 3) = 1 := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add]
  change residueRow ((3 * k + 1 : ℤ) : ZMod 3) 0 = false
  rw [ht]
  rfl

/-- The center is exactly the 001 repeat: phase two. -/
theorem periodicOrbit_center_phase2 (k : ℤ) : periodicOrbit (3 * k + 2) 0 = true := by
  have ht : ((3 * k + 2 : ℤ) : ZMod 3) = 2 := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add]
  change residueRow ((3 * k + 2 : ℤ) : ZMod 3) 0 = true
  rw [ht]
  rfl

/-- At time zero, W1,W2,...,W7 are 0,0,1,1,1,1,1. -/
theorem periodicOrbit_west_prefix :
    (periodicOrbit 0 (-1), periodicOrbit 0 (-2), periodicOrbit 0 (-3),
     periodicOrbit 0 (-4), periodicOrbit 0 (-5), periodicOrbit 0 (-6),
     periodicOrbit 0 (-7)) =
    (false, false, true, true, true, true, true) := by
  rfl

theorem periodicOrbit_W1_0 : periodicOrbit 0 (-1) = false := by rfl
theorem periodicOrbit_W1_1 : periodicOrbit 1 (-1) = false := by rfl
theorem periodicOrbit_W1_2 : periodicOrbit 2 (-1) = true := by rfl

/-- The second spatial phase is a one-cell translation of the same orbit. -/
def shiftedOrbit (t i : ℤ) : Bool := periodicOrbit t (i - 1)

def shiftedW1Pattern (t : ZMod 3) : Bool := ![false, true, true] (zmodFin t)

theorem shiftedOrbit_step (t i : ℤ) :
    shiftedOrbit (t + 1) i = rule30 (shiftedOrbit t (i - 1))
      (shiftedOrbit t i) (shiftedOrbit t (i + 1)) := by
  simpa [shiftedOrbit] using periodicOrbit_step t (i - 1)

theorem shiftedOrbit_time_period (t i : ℤ) :
    shiftedOrbit (t + 3) i = shiftedOrbit t i := by
  exact periodicOrbit_time_period t (i - 1)

theorem shiftedOrbit_center_all (t : ℤ) :
    shiftedOrbit t 0 = centerPattern (t : ZMod 3) := by
  exact periodicOrbit_W1_all t

theorem residueRow_W2_all : ∀ t : ZMod 3,
    residueRow t (-2) = shiftedW1Pattern t := by
  decide

theorem shiftedOrbit_W1_all (t : ℤ) :
    shiftedOrbit t (-1) = shiftedW1Pattern (t : ZMod 3) := by
  exact residueRow_W2_all (t : ZMod 3)

/-- At time zero in the translated phase, W1,...,W7 are 0,1,1,1,1,1,0. -/
theorem shiftedOrbit_west_prefix :
    (shiftedOrbit 0 (-1), shiftedOrbit 0 (-2), shiftedOrbit 0 (-3),
     shiftedOrbit 0 (-4), shiftedOrbit 0 (-5), shiftedOrbit 0 (-6),
     shiftedOrbit 0 (-7)) =
    (false, true, true, true, true, true, false) := by
  rfl

#print axioms zeroOrbit_step
#print axioms altRow_fixed_all
#print axioms altOrbit_step
#print axioms altOrbit_center
#print axioms altOrbit_W1
#print axioms altOrbit_E1
#print axioms altOrbit_E2
#print axioms residueRow_step_all
#print axioms periodicOrbit_step
#print axioms periodicOrbit_time_period
#print axioms periodicOrbit_space_period
#print axioms periodicOrbit_center_0
#print axioms periodicOrbit_center_1
#print axioms periodicOrbit_center_2
#print axioms residueRow_center_all
#print axioms residueRow_W1_all
#print axioms periodicOrbit_center_all
#print axioms periodicOrbit_W1_all
#print axioms periodicOrbit_center_phase0
#print axioms periodicOrbit_center_phase1
#print axioms periodicOrbit_center_phase2
#print axioms periodicOrbit_west_prefix
#print axioms periodicOrbit_W1_0
#print axioms periodicOrbit_W1_1
#print axioms periodicOrbit_W1_2
#print axioms shiftedOrbit_step
#print axioms shiftedOrbit_time_period
#print axioms shiftedOrbit_center_all
#print axioms residueRow_W2_all
#print axioms shiftedOrbit_W1_all
#print axioms shiftedOrbit_west_prefix
