import Mathlib

/-!
# Four-rule switch-mechanism audit

## Rule 210 parity refinement

The no-`11` Fibonacci count is exact for the relaxed existential east-seam
model, not for full Rule 210 orbits. In addition to the formal counterexamples
below, `reports/Claim4Independent.md` gives a general frontier induction showing
that all ones in a full-orbit `E1` word have one temporal parity. Consequently
the full-orbit west-word count is at most

`P(w) = 2 ^ ⌈w / 2⌉ + 2 ^ ⌊w / 2⌋ - 1`,

also after the ending-black last-bit flip, with asymptotic rate at most `1/2`
bit per white tick. Complete finite cones establish equality with the parity
family only for `w ≤ 8` under both endpoint conventions; counts through `w = 18`
are supporting evidence, not a general sufficiency proof. The all-`w` frontier
induction is a report proof, not a new all-`w` Lean theorem. This file formally
proves the local no-`11` law, the `E1(t) = 1 → E1(t+3) = 0` obstruction, and the
counterexamples needed to reject the unrelaxed claim.
-/

namespace Rule30Audit

def f30 (l c r : Bool) : Bool := l ^^ (c || r)
def f90 (l _c r : Bool) : Bool := l ^^ r
def f150 (l c r : Bool) : Bool := l ^^ c ^^ r
def f210 (l c r : Bool) : Bool := if c then l else (l ^^ r)

def bitNat (b : Bool) : Nat := if b then 1 else 0

def ruleNumber (f : Bool → Bool → Bool → Bool) : Nat :=
  128 * bitNat (f true true true) +
  64 * bitNat (f true true false) +
  32 * bitNat (f true false true) +
  16 * bitNat (f true false false) +
  8 * bitNat (f false true true) +
  4 * bitNat (f false true false) +
  2 * bitNat (f false false true) +
  bitNat (f false false false)

theorem ruleNumber_f30 : ruleNumber f30 = 30 := by decide
theorem ruleNumber_f90 : ruleNumber f90 = 90 := by decide
theorem ruleNumber_f150 : ruleNumber f150 = 150 := by decide
theorem ruleNumber_f210 : ruleNumber f210 = 210 := by decide

def LeftPermutive (f : Bool → Bool → Bool → Bool) : Prop :=
  ∀ (c r l1 l2 : Bool), f l1 c r = f l2 c r ↔ l1 = l2

def RightPermutive (f : Bool → Bool → Bool → Bool) : Prop :=
  ∀ (l c r1 r2 : Bool), f l c r1 = f l c r2 ↔ r1 = r2

theorem f90_left : LeftPermutive f90 := by
  intro c r l1 l2
  cases l1 <;> cases l2 <;> cases c <;> cases r <;> decide
theorem f90_right : RightPermutive f90 := by
  intro l c r1 r2
  cases l <;> cases c <;> cases r1 <;> cases r2 <;> decide
theorem f150_left : LeftPermutive f150 := by
  intro c r l1 l2
  cases l1 <;> cases l2 <;> cases c <;> cases r <;> decide
theorem f150_right : RightPermutive f150 := by
  intro l c r1 r2
  cases l <;> cases c <;> cases r1 <;> cases r2 <;> decide
theorem f30_left : LeftPermutive f30 := by
  intro c r l1 l2
  cases l1 <;> cases l2 <;> cases c <;> cases r <;> decide
theorem f210_left : LeftPermutive f210 := by
  intro c r l1 l2
  cases l1 <;> cases l2 <;> cases c <;> cases r <;> decide

theorem f30_not_right : ¬ RightPermutive f30 := by
  intro h
  have h1 := (h true true false true).mp rfl
  contradiction

theorem f210_not_right : ¬ RightPermutive f210 := by
  intro h
  have h1 := (h true true false true).mp rfl
  contradiction

theorem f210_formula (l c r : Bool) : f210 l c r = (l ^^ ((!c) && r)) := by
  cases l <;> cases c <;> cases r <;> decide

end Rule30Audit

namespace Rule30Audit

def IsOrbit (f : Bool → Bool → Bool → Bool) (x : ℕ → ℤ → Bool) : Prop :=
  ∀ (t : ℕ) (i : ℤ), x (t + 1) i = f (x t (i - 1)) (x t i) (x t (i + 1))

-- Exact centre and east-one seam laws on a white centre cell.
theorem f30_white_center (w e c' : Bool) (h : f30 w false e = c') :
    w = (c' ^^ e) := by
  cases w <;> cases e <;> cases c' <;> simp [f30] at h ⊢

theorem f90_white_center (w e c' : Bool) (h : f90 w false e = c') :
    w = (c' ^^ e) := by
  cases w <;> cases e <;> cases c' <;> simp [f90] at h ⊢

theorem f150_white_center (w e c' : Bool) (h : f150 w false e = c') :
    w = (c' ^^ e) := by
  cases w <;> cases e <;> cases c' <;> simp [f150] at h ⊢

theorem f210_white_center (w e c' : Bool) (h : f210 w false e = c') :
    w = (c' ^^ e) := by
  cases w <;> cases e <;> cases c' <;> simp [f210] at h ⊢

theorem f30_white_w1 (x : ℕ → ℤ → Bool) (horb : IsOrbit f30 x) (t : ℕ)
    (h0 : x t 0 = false) : x t (-1) = (x (t + 1) 0 ^^ x t 1) := by
  have h := horb t 0
  rw [h0] at h
  exact f30_white_center (x t (-1)) (x t 1) (x (t + 1) 0) h.symm

theorem f90_white_w1 (x : ℕ → ℤ → Bool) (horb : IsOrbit f90 x) (t : ℕ)
    (h0 : x t 0 = false) : x t (-1) = (x (t + 1) 0 ^^ x t 1) := by
  have h := horb t 0
  rw [h0] at h
  exact f90_white_center (x t (-1)) (x t 1) (x (t + 1) 0) h.symm

theorem f150_white_w1 (x : ℕ → ℤ → Bool) (horb : IsOrbit f150 x) (t : ℕ)
    (h0 : x t 0 = false) : x t (-1) = (x (t + 1) 0 ^^ x t 1) := by
  have h := horb t 0
  rw [h0] at h
  exact f150_white_center (x t (-1)) (x t 1) (x (t + 1) 0) h.symm

theorem f210_white_w1 (x : ℕ → ℤ → Bool) (horb : IsOrbit f210 x) (t : ℕ)
    (h0 : x t 0 = false) : x t (-1) = (x (t + 1) 0 ^^ x t 1) := by
  have h := horb t 0
  rw [h0] at h
  exact f210_white_center (x t (-1)) (x t 1) (x (t + 1) 0) h.symm

-- East-one evolution on a white centre cell.
theorem f30_white_e1 (e e2 : Bool) : f30 false e e2 = (e || e2) := by
  cases e <;> cases e2 <;> decide
theorem f90_white_e1 (e e2 : Bool) : f90 false e e2 = e2 := by
  cases e <;> cases e2 <;> decide
theorem f150_white_e1 (e e2 : Bool) : f150 false e e2 = (e ^^ e2) := by
  cases e <;> cases e2 <;> decide
theorem f210_white_e1 (e e2 : Bool) : f210 false e e2 = (if e then false else e2) := by
  cases e <;> cases e2 <;> decide

theorem f30_white_e1_mono (e e2 : Bool) : e ≤ f30 false e e2 := by
  cases e <;> cases e2 <;> decide

theorem f210_white_e1_no11 (e e2 : Bool) (he : e = true) : f210 false e e2 = false := by
  rw [he]
  simp [f210]

end Rule30Audit

namespace Rule30Audit

theorem rule30_e1_step (x : ℕ → ℤ → Bool) (horb : IsOrbit f30 x) (s : ℕ)
    (h0 : x s 0 = false) : x s 1 ≤ x (s + 1) 1 := by
  have h : x (s + 1) 1 = f30 (x s 0) (x s 1) (x s 2) := by
    simpa using horb s 1
  rw [h0, f30_white_e1] at h
  rw [h]
  cases x s 1 <;> cases x s 2 <;> decide

theorem rule30_e1_mono_interval (x : ℕ → ℤ → Bool) (horb : IsOrbit f30 x)
    (t w : ℕ) (hwhite : ∀ s, t ≤ s → s < t + w → x s 0 = false) :
    ∀ a b, a ≤ b → b ≤ w → x (t + a) 1 ≤ x (t + b) 1 := by
  intro a b hab hbw
  induction b generalizing a with
  | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      subst ha0
      exact le_refl _
  | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq
        exact le_refl _
      · have hab' : a ≤ b := by omega
        have hb' : b ≤ w := by omega
        have hprev := ih a hab' hb'
        have hstep := rule30_e1_step x horb (t + b)
          (hwhite (t + b) (by omega) (by omega))
        have hgoal : x (t + a) 1 ≤ x (t + (b + 1)) 1 := by
          have hb1 : t + (b + 1) = t + b + 1 := by omega
          rw [hb1]
          exact le_trans hprev hstep
        exact hgoal

theorem rule30_white_w1_nonfinal (x : ℕ → ℤ → Bool) (horb : IsOrbit f30 x)
    (s : ℕ) (hs0 : x s 0 = false) (hs1 : x (s + 1) 0 = false) :
    x s (-1) = x s 1 := by
  have h := f30_white_w1 x horb s hs0
  rw [hs1] at h
  simpa using h

theorem rule30_white_w1_final (x : ℕ → ℤ → Bool) (horb : IsOrbit f30 x)
    (s : ℕ) (hs0 : x s 0 = false) (hs1 : x (s + 1) 0 = true) :
    x s (-1) = (! x s 1) := by
  have h := f30_white_w1 x horb s hs0
  rw [hs1] at h
  rw [h]
  cases x s 1 <;> decide

theorem rule30_white_w1_final_compl (x : ℕ → ℤ → Bool) (horb : IsOrbit f30 x)
    (s : ℕ) (hs0 : x s 0 = false) (hs1 : x (s + 1) 0 = true) :
    (! x s (-1)) = x s 1 := by
  have h := rule30_white_w1_final x horb s hs0 hs1
  rw [h]
  cases x s 1 <;> decide

theorem rule30_white_run_ratchet (x : ℕ → ℤ → Bool) (horb : IsOrbit f30 x)
    (t w : ℕ) (hw : 2 ≤ w)
    (hwhite : ∀ s, t ≤ s → s < t + w → x s 0 = false)
    (hblack : x (t + w) 0 = true) :
    (∀ i, i ≤ w - 2 → x (t + i) (-1) = x (t + i) 1) ∧
    (x (t + w - 1) (-1) = (! x (t + w - 1) 1)) ∧
    (∀ i j, i ≤ j → j ≤ w - 2 → x (t + i) (-1) ≤ x (t + j) (-1)) ∧
    (x (t + w - 2) (-1) ≤ (! x (t + w - 1) (-1))) := by
  have hnonfinal : ∀ i, i ≤ w - 2 → x (t + i) (-1) = x (t + i) 1 := by
    intro i hi
    have hsi0 : x (t + i) 0 = false := hwhite (t + i) (by omega) (by omega)
    have hsi1 : x (t + i + 1) 0 = false := by
      have hlt : t + i + 1 < t + w := by omega
      exact hwhite (t + i + 1) (by omega) hlt
    simpa [Nat.add_assoc] using rule30_white_w1_nonfinal x horb (t + i) hsi0 hsi1
  have hfinal : x (t + w - 1) (-1) = (! x (t + w - 1) 1) := by
    have hs0 : x (t + w - 1) 0 = false := hwhite (t + w - 1) (by omega) (by omega)
    have hs1 : x (t + w - 1 + 1) 0 = true := by
      have heq : t + w - 1 + 1 = t + w := by omega
      rw [heq]
      exact hblack
    exact rule30_white_w1_final x horb (t + w - 1) hs0 hs1
  have hfinal_compl : (! x (t + w - 1) (-1)) = x (t + w - 1) 1 := by
    have hs0 : x (t + w - 1) 0 = false := hwhite (t + w - 1) (by omega) (by omega)
    have hs1 : x (t + w - 1 + 1) 0 = true := by
      have heq : t + w - 1 + 1 = t + w := by omega
      rw [heq]
      exact hblack
    exact rule30_white_w1_final_compl x horb (t + w - 1) hs0 hs1
  have hmono : ∀ i j, i ≤ j → j ≤ w - 2 → x (t + i) (-1) ≤ x (t + j) (-1) := by
    intro i j hij hj
    rw [hnonfinal i (by omega), hnonfinal j hj]
    exact rule30_e1_mono_interval x horb t w hwhite i j hij (by omega)
  have hlast : x (t + w - 2) (-1) ≤ (! x (t + w - 1) (-1)) := by
    have heq : t + w - 2 = t + (w - 2) := by omega
    have heq2 : t + w - 1 = t + (w - 1) := by omega
    rw [heq, hnonfinal (w - 2) (by omega), hfinal_compl, heq2]
    exact rule30_e1_mono_interval x horb t w hwhite (w - 2) (w - 1) (by omega) (by omega)
  exact ⟨hnonfinal, hfinal, hmono, hlast⟩

end Rule30Audit

namespace Rule30Audit

theorem f210_white_w1_nonfinal (x : ℕ → ℤ → Bool) (horb : IsOrbit f210 x)
    (s : ℕ) (hs0 : x s 0 = false) (hs1 : x (s + 1) 0 = false) :
    x s (-1) = x s 1 := by
  have h := f210_white_w1 x horb s hs0
  rw [hs1] at h
  rw [h]
  cases x s 1 <;> decide

theorem f210_white_w1_final (x : ℕ → ℤ → Bool) (horb : IsOrbit f210 x)
    (s : ℕ) (hs0 : x s 0 = false) (hs1 : x (s + 1) 0 = true) :
    x s (-1) = (! x s 1) := by
  have h := f210_white_w1 x horb s hs0
  rw [hs1] at h
  rw [h]
  cases x s 1 <;> decide

theorem f210_white_w1_final_compl (x : ℕ → ℤ → Bool) (horb : IsOrbit f210 x)
    (s : ℕ) (hs0 : x s 0 = false) (hs1 : x (s + 1) 0 = true) :
    (! x s (-1)) = x s 1 := by
  have h := f210_white_w1_final x horb s hs0 hs1
  rw [h]
  cases x s 1 <;> decide

theorem rule210_e1_no11_step (x : ℕ → ℤ → Bool) (horb : IsOrbit f210 x) (s : ℕ)
    (h0 : x s 0 = false) (he : x s 1 = true) : x (s + 1) 1 = false := by
  have h : x (s + 1) 1 = f210 (x s 0) (x s 1) (x s 2) := by
    simpa using horb s 1
  rw [h0, he] at h
  simpa [f210] using h

@[simp] theorem f210_false_false (r : Bool) : f210 false false r = r := by
  cases r <;> rfl

@[simp] theorem f210_false_true (r : Bool) : f210 false true r = false := rfl

@[simp] theorem f210_true_false (r : Bool) : f210 true false r = (! r) := by
  cases r <;> rfl

@[simp] theorem f210_true_true (r : Bool) : f210 true true r = true := rfl

-- Explicit local-seam counterexample for Rule 210:
-- centre 00001 and W1 prefix 1000 are locally consistent with E1=1001
-- (no adjacent E1 ones), but no two-sided Rule 210 orbit can realize them.
theorem rule210_unextendable_1000 (x : ℕ → ℤ → Bool) (horb : IsOrbit f210 x)
    (hc0 : x 0 0 = false) (hc1 : x 1 0 = false) (hc2 : x 2 0 = false)
    (hc3 : x 3 0 = false) (hc4 : x 4 0 = true)
    (hw0 : x 0 (-1) = true) (hw1 : x 1 (-1) = false)
    (hw2 : x 2 (-1) = false) (hw3 : x 3 (-1) = false) : False := by
  have he10 : x 0 1 = true := by
    have h := f210_white_w1_nonfinal x horb 0 hc0 hc1
    rw [hw0] at h
    exact h.symm
  have he11 : x 1 1 = false := by
    have h := f210_white_w1_nonfinal x horb 1 hc1 hc2
    rw [hw1] at h
    exact h.symm
  have he12 : x 2 1 = false := by
    have h := f210_white_w1_nonfinal x horb 2 hc2 hc3
    rw [hw2] at h
    exact h.symm
  have he13 : x 3 1 = true := by
    have h := f210_white_w1_final_compl x horb 3 hc3 hc4
    rw [hw3] at h
    simpa using h.symm
  have he2_1 : x 1 2 = false := by
    have h : x 2 1 = f210 (x 1 0) (x 1 1) (x 1 2) := by
      simpa using horb 1 1
    rw [hc1, he11] at h
    simpa [f210, he12] using h.symm
  have he2_2 : x 2 2 = true := by
    have h : x 3 1 = f210 (x 2 0) (x 2 1) (x 2 2) := by
      simpa using horb 2 1
    rw [hc2, he12] at h
    simpa [f210, he13] using h.symm
  have he2_0 : x 0 2 = false := by
    cases h20 : x 0 2 with
    | false => rfl
    | true =>
        have h : x 1 2 = f210 (x 0 1) (x 0 2) (x 0 3) := by
          simpa using horb 0 2
        rw [he10, h20, he2_1] at h
        simp at h
  have he3_0 : x 0 3 = true := by
    have h : x 1 2 = f210 (x 0 1) (x 0 2) (x 0 3) := by
      simpa using horb 0 2
    rw [he10, he2_0, he2_1] at h
    cases h30 : x 0 3 <;> simp [h30] at h ⊢
  have he3_1 : x 1 3 = true := by
    have h : x 2 2 = f210 (x 1 1) (x 1 2) (x 1 3) := by
      simpa using horb 1 2
    rw [he11, he2_1, he2_2] at h
    simpa using h.symm
  have hcontra : x 1 3 = false := by
    have h : x 1 3 = f210 (x 0 2) (x 0 3) (x 0 4) := by
      simpa using horb 0 3
    rw [he2_0, he3_0] at h
    simpa using h
  rw [he3_1] at hcontra
  contradiction

end Rule30Audit

namespace Rule30Audit

theorem rule210_e1_no11_interval (x : ℕ → ℤ → Bool) (horb : IsOrbit f210 x)
    (t w s : ℕ) (hwhite : ∀ u, t ≤ u → u < t + w → x u 0 = false)
    (hs : t ≤ s) (hs1 : s + 1 < t + w) (he : x s 1 = true) :
    x (s + 1) 1 = false :=
  rule210_e1_no11_step x horb s (hwhite s hs (by omega)) he

-- On the three-step white run 000 -> 1, W1 = 011 (adjacent ones) is
-- locally admissible for Rule 210 with E1 = 010 and E2(0)=1.
-- Thus a blanket "W1 has no adjacent ones" statement is false.
theorem f210_local_w1_011_adjacent_ones :
    f210 false false false = false ∧
    f210 true false true = false ∧
    f210 true false false = true ∧
    f210 false false true = true ∧
    f210 false true false = false := by
  decide

-- Rule 30 e1 monotonicity plus Rule 210 e1 no-11 are Bool-level laws,
-- not true for the opposite rules in the same direction.
theorem f30_not_e1_no11 : ∃ e e2 : Bool, e = true ∧ f30 false e e2 = true := by
  exact ⟨true, false, rfl, rfl⟩

theorem f210_not_e1_monotone : ∃ e e2 : Bool, e = true ∧ f210 false e e2 = false := by
  exact ⟨true, false, rfl, rfl⟩

end Rule30Audit

-- Axiom audit for every theorem above.
#print axioms Rule30Audit.ruleNumber_f30
#print axioms Rule30Audit.ruleNumber_f90
#print axioms Rule30Audit.ruleNumber_f150
#print axioms Rule30Audit.ruleNumber_f210
#print axioms Rule30Audit.f90_left
#print axioms Rule30Audit.f90_right
#print axioms Rule30Audit.f150_left
#print axioms Rule30Audit.f150_right
#print axioms Rule30Audit.f30_left
#print axioms Rule30Audit.f210_left
#print axioms Rule30Audit.f30_not_right
#print axioms Rule30Audit.f210_not_right
#print axioms Rule30Audit.f210_formula
#print axioms Rule30Audit.f30_white_center
#print axioms Rule30Audit.f90_white_center
#print axioms Rule30Audit.f150_white_center
#print axioms Rule30Audit.f210_white_center
#print axioms Rule30Audit.f30_white_w1
#print axioms Rule30Audit.f90_white_w1
#print axioms Rule30Audit.f150_white_w1
#print axioms Rule30Audit.f210_white_w1
#print axioms Rule30Audit.f30_white_e1
#print axioms Rule30Audit.f90_white_e1
#print axioms Rule30Audit.f150_white_e1
#print axioms Rule30Audit.f210_white_e1
#print axioms Rule30Audit.f30_white_e1_mono
#print axioms Rule30Audit.f210_white_e1_no11
#print axioms Rule30Audit.rule30_e1_step
#print axioms Rule30Audit.rule30_e1_mono_interval
#print axioms Rule30Audit.rule30_white_w1_nonfinal
#print axioms Rule30Audit.rule30_white_w1_final
#print axioms Rule30Audit.rule30_white_w1_final_compl
#print axioms Rule30Audit.rule30_white_run_ratchet
#print axioms Rule30Audit.f210_white_w1_nonfinal
#print axioms Rule30Audit.f210_white_w1_final
#print axioms Rule30Audit.f210_white_w1_final_compl
#print axioms Rule30Audit.rule210_e1_no11_step
#print axioms Rule30Audit.f210_false_false
#print axioms Rule30Audit.f210_false_true
#print axioms Rule30Audit.f210_true_false
#print axioms Rule30Audit.f210_true_true
#print axioms Rule30Audit.rule210_unextendable_1000
#print axioms Rule30Audit.rule210_e1_no11_interval
#print axioms Rule30Audit.f210_local_w1_011_adjacent_ones
#print axioms Rule30Audit.f30_not_e1_no11
#print axioms Rule30Audit.f210_not_e1_monotone
