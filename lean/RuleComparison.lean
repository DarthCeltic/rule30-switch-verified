import Mathlib

/-!
# Finite white-seam comparison of Wolfram rules 90, 150, 210, and 30

`wolfram n l c r` uses the standard Wolfram bit convention: the output is bit
`4*l + 2*c + r` of `n`.  The local formulas and all finite statements below are
checked by Lean's kernel reduction, not by an external oracle.
-/

namespace RuleComparison

/-- The output of elementary cellular automaton `n` on one Boolean neighborhood. -/
def wolfram (n : Nat) (l c r : Bool) : Bool :=
  Nat.testBit n (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Rule 90: left XOR right. -/
def rule90 (l _c r : Bool) : Bool := Bool.xor l r

/-- Rule 150: left XOR center XOR right. -/
def rule150 (l c r : Bool) : Bool := Bool.xor (Bool.xor l c) r

/-- Rule 210: `l XOR ((NOT c) AND r)`. -/
def rule210 (l c r : Bool) : Bool := Bool.xor l ((!c) && r)

/-- Rule 30: left XOR (center OR right). -/
def rule30 (l c r : Bool) : Bool := Bool.xor l (c || r)

theorem rule90_truth_table : ∀ l c r, rule90 l c r = wolfram 90 l c r := by
  decide

theorem rule150_truth_table : ∀ l c r, rule150 l c r = wolfram 150 l c r := by
  decide

theorem rule210_truth_table : ∀ l c r, rule210 l c r = wolfram 210 l c r := by
  decide

theorem rule30_truth_table : ∀ l c r, rule30 l c r = wolfram 30 l c r := by
  decide

/-- On a white-center tick all four rules give `c' = W1 XOR E1`. -/
theorem white_center_equations (w e : Bool) :
    rule90 w false e = Bool.xor w e ∧
    rule150 w false e = Bool.xor w e ∧
    rule210 w false e = Bool.xor w e ∧
    rule30 w false e = Bool.xor w e := by
  cases w <;> cases e <;> decide

/-- The white-center equation determines exactly one west bit. -/
theorem white_center_determines_west (w e cnext : Bool) :
    (rule90 w false e = cnext ↔ w = Bool.xor cnext e) ∧
    (rule150 w false e = cnext ↔ w = Bool.xor cnext e) ∧
    (rule210 w false e = cnext ↔ w = Bool.xor cnext e) ∧
    (rule30 w false e = cnext ↔ w = Bool.xor cnext e) := by
  cases w <;> cases e <;> cases cnext <;> decide

/-- The exact E1 update on a white-center tick, with E2 denoted by `q`. -/
theorem white_east_equations (e q : Bool) :
    rule90 false e q = q ∧
    rule150 false e q = Bool.xor e q ∧
    rule210 false e q = ((!e) && q) ∧
    rule30 false e q = (e || q) := by
  cases e <;> cases q <;> decide

/-- Rules 90 and 150 permit every E1 transition after existentially
quantifying E2. -/
theorem rules90_150_all_east_transitions (e enext : Bool) :
    (∃ q, rule90 false e q = enext) ∧
    (∃ q, rule150 false e q = enext) := by
  cases e <;> cases enext <;> decide

/-- Rule 210 permits precisely the E1 transitions excluding `1 -> 1`. -/
theorem rule210_east_transition (e enext : Bool) :
    (∃ q, rule210 false e q = enext) ↔ ¬(e = true ∧ enext = true) := by
  cases e <;> cases enext <;> decide

/-- Rule 30 permits precisely the nondecreasing E1 transitions. -/
theorem rule30_east_transition (e enext : Bool) :
    (∃ q, rule30 false e q = enext) ↔ (e = true → enext = true) := by
  cases e <;> cases enext <;> decide

/-- Literal two-tick witness that Rule 210 can realize W1=`11` on center `001`.
The four equations respectively check the two center updates and the two E1
updates, with E1=`100` and E2=`00`. -/
theorem rule210_ending_11_realizable :
    rule210 true false true = false ∧
    rule210 true false false = true ∧
    rule210 false true false = false ∧
    rule210 false false false = false := by
  decide

/-- Rule 210 cannot realize W1=`10` on center `001`: the center equations
would force E1=`11`, while the east equation forbids that transition. -/
theorem rule210_ending_10_not_realizable :
    ∀ e0 e1 q0,
      rule210 true false e0 = false →
      rule210 false false e1 = true →
      rule210 false e0 q0 = e1 → False := by
  decide

/-- Exact length-two Rule 210 ending-black seam word set is `{00,01,11}`.
The existential variables are E1(0..2) and E2(0..1). -/
theorem rule210_length2_ending_words (w0 w1 : Bool) :
    (∃ e0 e1 e2 q0 q1,
      rule210 w0 false e0 = false ∧
      rule210 false e0 q0 = e1 ∧
      rule210 w1 false e1 = true ∧
      rule210 false e1 q1 = e2) ↔ (w0 = false ∨ w1 = true) := by
  cases w0 <;> cases w1 <;> decide

/-- Exact length-two Rule 210 interior seam word set is the no-11 set
`{00,01,10}`. -/
theorem rule210_length2_interior_words (w0 w1 : Bool) :
    (∃ e0 e1 e2 q0 q1,
      rule210 w0 false e0 = false ∧
      rule210 false e0 q0 = e1 ∧
      rule210 w1 false e1 = false ∧
      rule210 false e1 q1 = e2) ↔ ¬(w0 = true ∧ w1 = true) := by
  cases w0 <;> cases w1 <;> decide

/-- Right-neighbor witnesses for Rules 90 and 150.  Given left and center
traces and the desired next center bit, these formulas construct the right
bit.  Iterating them eastward realizes any prescribed E1 trace. -/
theorem rule90_150_right_extension (l a anext : Bool) :
    rule90 l a (Bool.xor anext l) = anext ∧
    rule150 l a (Bool.xor (Bool.xor anext l) a) = anext := by
  cases l <;> cases a <;> cases anext <;> decide

/-- Left-neighbor witnesses for all four rules.  Iterating these formulas
westward shows that no additional west-side restriction can appear. -/
theorem all_rules_left_extension (a r anext : Bool) :
    rule90 (Bool.xor anext r) a r = anext ∧
    rule150 (Bool.xor (Bool.xor anext a) r) a r = anext ∧
    rule210 (Bool.xor anext ((!a) && r)) a r = anext ∧
    rule30 (Bool.xor anext (a || r)) a r = anext := by
  cases a <;> cases r <;> cases anext <;> decide

/-- The first obstruction beyond no-11.  Here `e,q,r,s` are the initial
values of E1,E2,E3,E4.  The nested definitions replay three actual Rule 210
updates with white left boundary at the center.  Thus E1(t)=1 forces
E1(t+3)=0, ruling out the seam-only word `1001` in every full east cone. -/
theorem rule210_gap_three_boolean (e q r s : Bool) : e = true →
    (let e1 := rule210 false e q
     let q1 := rule210 e q r
     let r1 := rule210 q r s
     let e2 := rule210 false e1 q1
     let q2 := rule210 e1 q1 r1
     let e3 := rule210 false e2 q2
     e3) = false := by
  cases e <;> cases q <;> cases r <;> cases s <;> decide

/-- Function-trace form of `rule210_gap_three_boolean`.  Only the displayed
six east updates are needed; all other cells and times are irrelevant. -/
theorem rule210_gap_three_trace (e q r s : Nat → Bool)
    (he0 : e 1 = rule210 false (e 0) (q 0))
    (hq0 : q 1 = rule210 (e 0) (q 0) (r 0))
    (hr0 : r 1 = rule210 (q 0) (r 0) (s 0))
    (he1 : e 2 = rule210 false (e 1) (q 1))
    (hq1 : q 2 = rule210 (e 1) (q 1) (r 1))
    (he2 : e 3 = rule210 false (e 2) (q 2))
    (he : e 0 = true) : e 3 = false := by
  rw [he2, he1, hq1, he0, hq0, hr0]
  exact rule210_gap_three_boolean (e 0) (q 0) (r 0) (s 0) he

end RuleComparison

#print axioms RuleComparison.rule90_truth_table
#print axioms RuleComparison.rule150_truth_table
#print axioms RuleComparison.rule210_truth_table
#print axioms RuleComparison.rule30_truth_table
#print axioms RuleComparison.white_center_equations
#print axioms RuleComparison.white_center_determines_west
#print axioms RuleComparison.white_east_equations
#print axioms RuleComparison.rules90_150_all_east_transitions
#print axioms RuleComparison.rule210_east_transition
#print axioms RuleComparison.rule30_east_transition
#print axioms RuleComparison.rule210_ending_11_realizable
#print axioms RuleComparison.rule210_ending_10_not_realizable
#print axioms RuleComparison.rule210_length2_ending_words
#print axioms RuleComparison.rule210_length2_interior_words
#print axioms RuleComparison.rule90_150_right_extension
#print axioms RuleComparison.all_rules_left_extension
#print axioms RuleComparison.rule210_gap_three_boolean
#print axioms RuleComparison.rule210_gap_three_trace
