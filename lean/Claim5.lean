import Mathlib

/-!
Claim 5: consequences of the exact S2 projected graph.

The Python/C++ files in this directory certify the cone enumeration.  This
file proves the Rule-30 west trace calculation and the graph-path arguments
without adding any axioms.  `ProjectedPath` is explicitly a path in the finite
projection, not a claim that every such path extends to a global Rule-30 orbit.
-/

namespace Rule30S2

inductive V where
  | s0011000 | s0011111 | s0110011 | s0111001
  | s0111110 | s1101000 | s1101001 | s1101111
  deriving DecidableEq, Repr

open V

/-- The two vertices of the second cyclic SCC. -/
abbrev A : V := s0110011
abbrev B : V := s1101001

@[simp] def rule30 (l c r : Bool) : Bool := xor l (c || r)

/-- The first four outward west bits, in the order W1,W2,W3,W4. -/
@[simp] def b1 : V → Bool
  | s0011000 => false | s0011111 => false | s0110011 => false
  | s0111001 => false | s0111110 => false | s1101000 => true
  | s1101001 => true  | s1101111 => true

@[simp] def b2 : V → Bool
  | s0011000 => false | s0011111 => false | s0110011 => true
  | s0111001 => true  | s0111110 => true  | s1101000 => true
  | s1101001 => true  | s1101111 => true

@[simp] def b3 : V → Bool
  | s0011000 => true | s0011111 => true | s0110011 => true
  | s0111001 => true | s0111110 => true | s1101000 => false
  | s1101001 => false | s1101111 => false

@[simp] def b4 : V → Bool
  | s0011000 => true | s0011111 => true | s0110011 => false
  | s0111001 => true | s0111110 => true | s1101000 => true
  | s1101001 => true | s1101111 => true

/-- West trace at times 0,1,2,3 when the center starts with 0,0,1.
Only W1,...,W4 at time zero are needed. -/
def westTrace001 (a1 a2 a3 a4 : Bool) : Bool × Bool × Bool × Bool :=
  let w11 := rule30 a2 a1 false
  let w21 := rule30 a3 a2 a1
  let w31 := rule30 a4 a3 a2
  let w12 := rule30 w21 w11 false
  let w22 := rule30 w31 w21 w11
  let w13 := rule30 w22 w12 true
  (a1, w11, w12, w13)

def trace (s : V) : Bool × Bool × Bool × Bool :=
  westTrace001 (b1 s) (b2 s) (b3 s) (b4 s)

/-- The trace formula is just scalar Rule 30 on the west columns; no east
state hypothesis is used once the displayed center bits are known. -/
theorem westTrace_correct (w1 w2 w3 w4 c : ℕ → Bool)
    (h1 : ∀ t, w1 (t+1) = rule30 (w2 t) (w1 t) (c t))
    (h2 : ∀ t, w2 (t+1) = rule30 (w3 t) (w2 t) (w1 t))
    (h3 : ∀ t, w3 (t+1) = rule30 (w4 t) (w3 t) (w2 t))
    (hc0 : c 0 = false) (hc1 : c 1 = false) (hc2 : c 2 = true) :
    (w1 0, w1 1, w1 2, w1 3) = westTrace001 (w1 0) (w2 0) (w3 0) (w4 0) := by
  simp_all [westTrace001]

/-- At a black center with next center zero, the seam equation forces W1=1. -/
theorem black_zero_next_forces_w1 {w e : Bool}
    (h : rule30 w true e = false) : w = true := by
  cases w <;> cases e <;> simp_all

/-- Exact directed edges of the three-block S2 projection. -/
def Step : V → V → Prop
  | s1101000, s0111110 => True
  | s1101000, s0111001 => True
  | s0011000, s0111110 => True
  | s0111110, s0111110 => True
  | s0111110, s0111001 => True
  | s1101001, s0110011 => True
  | s0111001, s0011111 => True
  | s0110011, s1101000 => True
  | s0110011, s1101001 => True
  | s0110011, s1101111 => True
  | s1101111, s0011000 => True
  | s1101111, s0011111 => True
  | s0011111, s0011000 => True
  | s0011111, s0011111 => True
  | _, _ => False

def SCC1 (s : V) : Prop :=
  s = s0011000 ∨ s = s0011111 ∨ s = s0111001 ∨ s = s0111110

def SCC2 (s : V) : Prop := s = A ∨ s = B

/-- The four W1 values observed over one three-tick block. -/
def Observed (p : ℕ → V) (W : ℕ → Bool) (m : ℕ) : Prop :=
  (W (3*m), W (3*m+1), W (3*m+2), W (3*m+3)) = trace (p m)

structure ProjectedPath (p : ℕ → V) (W : ℕ → Bool) : Prop where
  step : ∀ m, Step (p m) (p (m+1))
  observed : ∀ m, Observed p W m

/-- A path enters SCC1 and remains there. -/
def EventuallySCC1 (p : ℕ → V) : Prop :=
  ∃ m, ∀ k, SCC1 (p (m+k))

theorem trace_values :
    trace s0011000 = (false, false, true, false) ∧
    trace s0011111 = (false, false, true, false) ∧
    trace A        = (false, true,  true, true)  ∧
    trace s0111001 = (false, true,  true, false) ∧
    trace s0111110 = (false, true,  true, false) ∧
    trace s1101000 = (true,  false, true, false) ∧
    trace B        = (true,  false, true, false) ∧
    trace s1101111 = (true,  false, true, false) := by
  decide

/-- Refutation of the fixed-block SCC1 iff: A is in SCC2, not SCC1,
but its block has W1(0)=0 and W1(2)=1. -/
theorem fixed_block_condition_does_not_characterize_SCC1 :
    SCC2 A ∧ ¬ SCC1 A ∧ trace A = (false, true, true, true) := by
  refine ⟨Or.inl rfl, ?_, rfl⟩
  simp [SCC1]

theorem scc1_closed {s t : V} (hs : SCC1 s) (h : Step s t) : SCC1 t := by
  cases s <;> cases t <;> simp_all [SCC1, Step]

theorem outside_scc2_leads_to_scc1 {s t : V}
    (hs : ¬ SCC2 s) (h : Step s t) : SCC1 t := by
  cases s <;> cases t <;> simp_all [SCC1, SCC2, Step]

/-- The valid finite-graph dichotomy.  No assertion about realizability of
an arbitrary graph path by an infinite Rule-30 orbit is made. -/
theorem projected_path_dichotomy (p : ℕ → V)
    (hstep : ∀ m, Step (p m) (p (m+1))) :
    EventuallySCC1 p ∨ ∀ m, SCC2 (p m) := by
  by_cases h : ∀ m, SCC2 (p m)
  · exact Or.inr h
  · left
    push_neg at h
    obtain ⟨n, hn⟩ := h
    have hstart : SCC1 (p (n+1)) := by
      apply outside_scc2_leads_to_scc1 hn
      simpa using hstep n
    refine ⟨n+1, ?_⟩
    intro k
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
        have hh := scc1_closed ih (hstep (n+1+k))
        convert hh using 1 <;> omega

theorem step_from_A {t : V} (ht : SCC2 t) (h : Step A t) : t = B := by
  cases t <;> simp_all [SCC2, Step]

theorem step_from_B {t : V} (ht : SCC2 t) (h : Step B t) : t = A := by
  cases t <;> simp_all [SCC2, Step]

theorem alternates_from_A (p : ℕ → V)
    (hstep : ∀ m, Step (p m) (p (m+1))) (hSCC : ∀ m, SCC2 (p m))
    (h0 : p 0 = A) :
    ∀ k, p (2*k) = A ∧ p (2*k+1) = B := by
  intro k
  induction k with
  | zero =>
      have hs : Step A (p 1) := by simpa [h0] using hstep 0
      have h1 := step_from_A (hSCC 1) hs
      simpa [h0] using And.intro h0 h1
  | succ k ih =>
      have hsB : Step B (p (2*k+2)) := by
        have hh := hstep (2*k+1)
        rw [ih.2] at hh
        convert hh using 1 <;> omega
      have hA : p (2*k+2) = A := step_from_B (hSCC (2*k+2)) hsB
      have hsA : Step A (p (2*k+3)) := by
        have hh := hstep (2*k+2)
        rw [hA] at hh
        convert hh using 1 <;> omega
      have hB : p (2*k+3) = B := step_from_A (hSCC (2*k+3)) hsA
      constructor
      · convert hA using 1 <;> omega
      · convert hB using 1 <;> omega

theorem alternates_from_B (p : ℕ → V)
    (hstep : ∀ m, Step (p m) (p (m+1))) (hSCC : ∀ m, SCC2 (p m))
    (h0 : p 0 = B) :
    ∀ k, p (2*k) = B ∧ p (2*k+1) = A := by
  intro k
  induction k with
  | zero =>
      have hs : Step B (p 1) := by simpa [h0] using hstep 0
      have h1 := step_from_B (hSCC 1) hs
      simpa [h0] using And.intro h0 h1
  | succ k ih =>
      have hsA : Step A (p (2*k+2)) := by
        have hh := hstep (2*k+1)
        rw [ih.2] at hh
        convert hh using 1 <;> omega
      have hB : p (2*k+2) = B := step_from_A (hSCC (2*k+2)) hsA
      have hsB : Step B (p (2*k+3)) := by
        have hh := hstep (2*k+2)
        rw [hB] at hh
        convert hh using 1 <;> omega
      have hA : p (2*k+3) = A := step_from_B (hSCC (2*k+3)) hsB
      constructor
      · convert hB using 1 <;> omega
      · convert hA using 1 <;> omega

/-- Starting SCC2 at A forces the six-tick word 011101, in the exact
phase convention center(0..2)=001 and state A at block zero. -/
theorem pattern_from_A (p : ℕ → V) (W : ℕ → Bool)
    (hp : ProjectedPath p W) (hSCC : ∀ m, SCC2 (p m)) (h0 : p 0 = A) :
    ∀ k, W (6*k) = false ∧ W (6*k+1) = true ∧ W (6*k+2) = true ∧
         W (6*k+3) = true ∧ W (6*k+4) = false ∧ W (6*k+5) = true := by
  have hAlt := alternates_from_A p hp.step hSCC h0
  intro k
  have hA := hp.observed (2*k)
  unfold Observed at hA
  rw [(hAlt k).1] at hA
  have hB := hp.observed (2*k+1)
  unfold Observed at hB
  rw [(hAlt k).2] at hB
  simp [trace, westTrace001] at hA hB
  rcases hA with ⟨a0, a1, a2, a3⟩
  rcases hB with ⟨b0, b1, b2, b3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 6*k = 3*(2*k) by omega]; exact a0
  · rw [show 6*k+1 = 3*(2*k)+1 by omega]; exact a1
  · rw [show 6*k+2 = 3*(2*k)+2 by omega]; exact a2
  · rw [show 6*k+3 = 3*(2*k+1) by omega]; exact b0
  · rw [show 6*k+4 = 3*(2*k+1)+1 by omega]; exact b1
  · rw [show 6*k+5 = 3*(2*k+1)+2 by omega]; exact b2

/-- Starting the same SCC at B forces the rotated word 101011, not 011101. -/
theorem pattern_from_B (p : ℕ → V) (W : ℕ → Bool)
    (hp : ProjectedPath p W) (hSCC : ∀ m, SCC2 (p m)) (h0 : p 0 = B) :
    ∀ k, W (6*k) = true ∧ W (6*k+1) = false ∧ W (6*k+2) = true ∧
         W (6*k+3) = false ∧ W (6*k+4) = true ∧ W (6*k+5) = true := by
  have hAlt := alternates_from_B p hp.step hSCC h0
  intro k
  have hB := hp.observed (2*k)
  unfold Observed at hB
  rw [(hAlt k).1] at hB
  have hA := hp.observed (2*k+1)
  unfold Observed at hA
  rw [(hAlt k).2] at hA
  simp [trace, westTrace001] at hA hB
  rcases hA with ⟨a0, a1, a2, a3⟩
  rcases hB with ⟨b0, b1, b2, b3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 6*k = 3*(2*k) by omega]; exact b0
  · rw [show 6*k+1 = 3*(2*k)+1 by omega]; exact b1
  · rw [show 6*k+2 = 3*(2*k)+2 by omega]; exact b2
  · rw [show 6*k+3 = 3*(2*k+1) by omega]; exact a0
  · rw [show 6*k+4 = 3*(2*k+1)+1 by omega]; exact a1
  · rw [show 6*k+5 = 3*(2*k+1)+2 by omega]; exact a2

/-- SCC1 forces the block-initial W1 bit to be zero. -/
theorem observed_scc1_w0 (p : ℕ → V) (W : ℕ → Bool) (m : ℕ)
    (ho : Observed p W m) (hs : SCC1 (p m)) : W (3*m) = false := by
  cases h : p m <;> simp_all [SCC1, Observed, trace, westTrace001]

/-- Repaired global iff: entering SCC1 is characterized by eventually zero
block-initial W1 bits, not by a zero at one isolated block. -/
theorem eventually_scc1_iff_eventually_w0 (p : ℕ → V) (W : ℕ → Bool)
    (hp : ProjectedPath p W) :
    EventuallySCC1 p ↔ ∃ N, ∀ m, N ≤ m → W (3*m) = false := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro m hm
    apply observed_scc1_w0 p W m (hp.observed m)
    have hh := hN (m-N)
    rwa [Nat.add_sub_of_le hm] at hh
  · intro h
    rcases projected_path_dichotomy p hp.step with h1 | h2
    · exact h1
    · exfalso
      obtain ⟨N, hN⟩ := h
      rcases h2 0 with h0 | h0
      · have hp6 := pattern_from_A p W hp h2 h0 N
        have ht := hp6.2.2.2.1
        have hf := hN (2*N+1) (by omega)
        rw [show 3*(2*N+1) = 6*N+3 by omega] at hf
        rw [ht] at hf
        contradiction
      · have hp6 := pattern_from_B p W hp h2 h0 N
        have ht := hp6.1
        have hf := hN (2*N) (by omega)
        rw [show 3*(2*N) = 6*N by omega] at hf
        rw [ht] at hf
        contradiction

/-- Conditional Q001 reduction: any independent theorem excluding a permanent
SCC2 path (for example Kopra width-two under its number-like hypothesis)
forces eventual SCC1.  The exclusion hypothesis is explicit; this file does
not silently extend Kopra to arbitrary bi-infinite configurations. -/
theorem eventually_scc1_of_not_permanent_scc2 (p : ℕ → V)
    (hstep : ∀ m, Step (p m) (p (m+1)))
    (hkill : ¬ (∀ m, SCC2 (p m))) : EventuallySCC1 p := by
  rcases projected_path_dichotomy p hstep with h | h
  · exact h
  · exact False.elim (hkill h)

#print axioms eventually_scc1_of_not_permanent_scc2
#print axioms westTrace_correct
#print axioms black_zero_next_forces_w1
#print axioms trace_values
#print axioms fixed_block_condition_does_not_characterize_SCC1
#print axioms scc1_closed
#print axioms outside_scc2_leads_to_scc1
#print axioms projected_path_dichotomy
#print axioms step_from_A
#print axioms step_from_B
#print axioms alternates_from_A
#print axioms alternates_from_B
#print axioms pattern_from_A
#print axioms pattern_from_B
#print axioms observed_scc1_w0
#print axioms eventually_scc1_iff_eventually_w0

end Rule30S2
