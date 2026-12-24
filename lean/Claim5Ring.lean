import Mathlib

/-! A concrete two-sided periodic realization of an S2/SCC1 self-loop.
Rows are 12-bit rings; bit j is position j modulo 12. -/
namespace Rule30Ring12

/-- Numeric rotation and Rule 30 on a 12-bit ring. -/
def step (x : ℕ) : ℕ :=
  let l := (x <<< 1) ||| (x >>> 11)
  let r := (x >>> 1) ||| (x <<< 11)
  (l ^^^ (x ||| r)) % 4096

def c (x : ℕ) : Bool := x.testBit 0
def w1 (x : ℕ) : Bool := x.testBit 11

/-- Seven west bits, nearest first, at a block time divisible by three. -/
def state7 (x : ℕ) : List Bool :=
  [x.testBit 11, x.testBit 10, x.testBit 9, x.testBit 8,
   x.testBit 7, x.testBit 6, x.testBit 5]

theorem cycle_996 : step 996 = 1086 ∧ step 1086 = 3651 ∧ step 3651 = 996 := by
  decide

theorem center_and_west_trace :
    [c 996, c 1086, c 3651, c 996, c 1086, c 3651, c 996] =
      [false, false, true, false, false, true, false] ∧
    [w1 996, w1 1086, w1 3651, w1 996] = [false, false, true, false] ∧
    state7 996 = [false, false, true, true, true, true, true] := by
  decide

/-- The row at time three is identical, so the seven-bit state 0011111
has a genuine self-loop, not merely an independently witnessed graph edge. -/
theorem scc1_self_loop_realized : step (step (step 996)) = 996 := by
  decide

#print axioms cycle_996
#print axioms center_and_west_trace
#print axioms scc1_self_loop_realized

end Rule30Ring12
