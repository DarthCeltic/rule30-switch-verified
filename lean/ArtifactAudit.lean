import Mathlib

/-!
# Artifact audit for GENERALIZATION.json / GENERALIZATION.md (m4, d7)

Finite Rule 30 definitions and decidably checked transcriptions of the source
artifacts.  Numeric 2^20 cone enumerations and width sweeps are reproduced by
`audit_artifacts.py`; this file checks the finite logical content and the
counterexample to the prompt's pointwise SCC1 iff condition.
-/

namespace Rule30ArtifactAudit

/-- Rule 30 local rule: F(l,c,r) = l XOR (c OR r). -/
def r30 (l c r : Bool) : Bool := Bool.xor l (c || r)

/-- Bit `k` (0 = nearest to center, i.e. W1/E1) of a Nat-coded state. -/
def bit (m k : Nat) : Bool := (m / 2 ^ k) % 2 == 1

/-- Pack the first `n` bits of `f` into a Nat (bit 0 = first). -/
def pack (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => pack f n + (if f n then 2 ^ n else 0)

/-- One forced west-boundary update on a width-7 state with boundary W0=c. -/
def wNext (c : Bool) (s i : Nat) : Bool :=
  let wip1 := bit s (i + 1)
  let wi := bit s i
  let wim1 := if i = 0 then c else bit s (i - 1)
  Bool.xor wip1 (wi || wim1)

def westStep (c : Bool) (s : Nat) : Nat :=
  pack (fun i => wNext c s i) 7

/-- W1(0), W1(1), W1(2) for a west spatial state s under center phases 0,0,1. -/
def temporalTriple (s : Nat) : List Bool :=
  let s1 := westStep false s
  let s2 := westStep false s1
  [bit s 0, bit s1 0, bit s2 0]

/-- The prompt's pointwise condition W1(3m)=0 and W1(3m+2)=1, computed from
a width-7 spatial state at time 3m and center phases 0,0,1. -/
def condW1 (s : Nat) : Bool :=
  (!bit s 0) && (bit (westStep false (westStep false s)) 0)

/-! ## One-block cone enumeration for the period words 01 and 011 -/

def initCone (R wm em : Nat) : List Bool :=
  (List.range (2 * R + 1)).map fun idx =>
    if idx < R then bit wm (R - idx - 1)
    else if idx = R then false
    else bit em (idx - R - 1)

def stepRow : List Bool → List Bool
  | a :: b :: c :: rest => r30 a b c :: stepRow (b :: c :: rest)
  | _ => []

def centerTraceAux : Nat → Nat → List Bool → List Bool
  | 0, R, row => [row.getD R false]
  | T + 1, R, row => row.getD R false :: centerTraceAux T (R - 1) (stepRow row)

def coneTrace (R wm em : Nat) : List Bool :=
  centerTraceAux R R (initCone R wm em)

def coneValid (R : Nat) (trace : List Bool) (wm em : Nat) : Bool :=
  coneTrace R wm em == trace

/-- Complete finite enumeration of the 16 radius-2 cones for word 01:
projection states and east extensions, coded bit0 = nearest. -/
theorem word01_one_block_enumeration :
    ∀ wm em : Fin 4,
      coneValid 2 [false, true, false] wm.val em.val = true ↔
        ((wm.val = 1 ∧ (em.val = 0 ∨ em.val = 2)) ∨
         (wm.val = 2 ∧ (em.val = 1 ∨ em.val = 3))) := by
  decide

/-- Complete finite enumeration of the 64 radius-3 cones for word 011. -/
theorem word011_one_block_enumeration :
    ∀ wm em : Fin 8,
      coneValid 3 [false, true, true, false] wm.val em.val = true ↔
        ((wm.val = 0 ∧ em.val % 2 = 1) ∨
         (wm.val = 7 ∧ em.val % 2 = 0)) := by
  decide

/-- Black-only phase test for word 01: at t=1, c=1 forces W1(1)=1. -/
def blackOK01 (s : Nat) : Bool := bit (westStep false s) 0

/-- Black-only phase test for word 011: at t=1 W1(1)=0 and at t=2 W1(2)=1. -/
def blackOK011 (s : Nat) : Bool :=
  let s1 := westStep false s
  let s2 := westStep true s1
  (!bit s1 0) && (bit s2 0)

theorem word01_black_phase_states :
    ∀ s : Fin 4, blackOK01 s.val = true ↔ (s.val = 1 ∨ s.val = 2) := by
  decide

theorem word011_black_phase_states :
    ∀ s : Fin 8, blackOK011 s.val = true ↔ (s.val = 0 ∨ s.val = 7) := by
  decide

/-! ## Artifact S1/S2 projected graphs (transcribed from GENERALIZATION.json) -/

/-- S1 states: 0011=12, 0110=6, 0111=14, 1101=11. -/
def s1States : List Nat := [6, 11, 12, 14]

/-- S2 states: 0011000=12, 0011111=124, 0110011=102, 0111001=78,
0111110=62, 1101000=11, 1101001=75, 1101111=123. -/
def s2States : List Nat := [11, 12, 62, 75, 78, 102, 123, 124]

/-- Cyclic SCC1 of S2 graph: 0011000=12, 0011111=124, 0111001=78, 0111110=62. -/
def s2Scc1 : List Nat := [12, 62, 78, 124]

/-- Cyclic SCC2 of S2 graph: 0110011=102, 1101001=75. -/
def s2Scc2 : List Nat := [102, 75]

/-- Non-cyclic transient vertices of S2 graph: 1101000=11, 1101111=123. -/
def s2Transients : List Nat := [11, 123]

/-- Transcribed S2 graph edges (14 edges). -/
def s2Edges : List (Nat × Nat) :=
  [(11, 62), (11, 78), (12, 62), (62, 62), (62, 78), (75, 102), (78, 124),
   (102, 11), (102, 75), (102, 123), (123, 12), (123, 124), (124, 12),
   (124, 124)]

/-- Transcribed S1 graph edges (8 edges). -/
def s1Edges : List (Nat × Nat) :=
  [(6, 11), (11, 6), (11, 12), (11, 14), (12, 12), (12, 14), (14, 12),
   (14, 14)]

def s2Edge (a b : Nat) : Bool :=
  s2Edges.any fun e => e.1 == a && e.2 == b

def s1Edge (a b : Nat) : Bool :=
  s1Edges.any fun e => e.1 == a && e.2 == b

/-- Reachability within at most `n` S2 edges. -/
def reachS2 : Nat → Nat → Nat → Bool
  | 0, a, b => a == b
  | n + 1, a, b =>
      (a == b) || s2States.any (fun c => s2Edge a c && reachS2 n c b)

theorem s2_vertices_partition :
    s2States.length = 8 ∧
    s2States.all (fun s =>
      (s2Scc1.contains s || s2Scc2.contains s || s2Transients.contains s)) = true ∧
    (s2Scc1.contains 102) = false ∧
    (s2Scc2.contains 12) = false := by
  decide

theorem s2_scc1_closed_and_strong :
    s2Scc1.all (fun a =>
      s2Scc1.all (fun b => reachS2 7 a b) &&
      s2States.all (fun b => !s2Edge a b || s2Scc1.contains b)) = true := by
  decide

theorem s2_scc2_strong_and_exits :
    reachS2 1 102 75 = true ∧
    reachS2 1 75 102 = true ∧
    s2Edge 102 75 = true ∧
    s2Edge 102 11 = true ∧
    s2Edge 102 123 = true := by
  decide

theorem s2_transients_lead_to_scc1 :
    s2Edge 11 62 = true ∧ s2Edge 11 78 = true ∧
    s2Edge 123 12 = true ∧ s2Edge 123 124 = true := by
  decide

theorem s2_edge_list_lengths :
    s2Edges.length = 14 ∧ s1Edges.length = 8 ∧
    s2States.length = 8 ∧ s1States.length = 4 := by
  decide

/-- Reachability within at most `n` S1 edges. -/
def reachS1 : Nat → Nat → Nat → Bool
  | 0, a, b => a == b
  | n + 1, a, b =>
      (a == b) || s1States.any (fun c => s1Edge a c && reachS1 n c b)

/-- S1 SCC {0011=12,0111=14} is closed and strongly connected. -/
theorem s1_scc_A_closed_and_strong :
    [12, 14].all (fun a =>
      [12, 14].all (fun b => reachS1 3 a b) &&
      s1States.all (fun b => !s1Edge a b || ([12, 14].contains b))) = true := by
  decide

/-- S1 SCC {0110=6,1101=11} is strongly connected and has exits to {12,14}. -/
theorem s1_scc_B_strong_with_exits :
    reachS1 1 6 11 = true ∧ reachS1 1 11 6 = true ∧
    s1Edge 11 12 = true ∧ s1Edge 11 14 = true ∧
    s1Edge 12 6 = false ∧ s1Edge 14 6 = false := by
  decide

/-- Explicit 2-cycle and exits in S1 graph: 6 -> 11 -> 6, and 11 exits to 12,14. -/
theorem s1_scc_B_cycle_exits :
    s1Edge 6 11 = true ∧ s1Edge 11 6 = true ∧
    s1Edge 11 12 = true ∧ s1Edge 11 14 = true ∧
    s1Edge 12 6 = false ∧ s1Edge 14 6 = false := by
  decide

/-! ## Pointwise SCC1 "iff" audit and period-6 forcing -/

/-- The four states of SCC1 all satisfy the pointwise condition. -/
theorem scc1_all_satisfy_cond :
    s2Scc1.all (fun s => condW1 s) = true := by
  decide

/-- Counterexample to the prompt's pointwise "SCC1 iff W1(3m)=0 ∧ W1(3m+2)=1":
state 0110011 (code 102) is in SCC2 and satisfies the condition. -/
theorem pointwise_scc1_iff_counterexample :
    condW1 102 = true ∧ s2Scc1.contains 102 = false := by
  decide

/-- On all eight S2 states the second conjunct W1(3m+2)=1 is automatic
whenever W1(3m)=0; the condition reduces to W1(3m)=0. -/
theorem condW1_iff_zero_on_s2 :
    s2States.all (fun s => condW1 s == !bit s 0) = true := by
  decide

/-- SCC2 alternates: 102 satisfies the condition, 75 does not. -/
theorem scc2_condition_alternates :
    condW1 102 = true ∧ condW1 75 = false := by
  decide

/-- The temporal W1 triples for the two SCC2 states. -/
theorem scc2_temporal_triples :
    temporalTriple 102 = [false, true, true] ∧
    temporalTriple 75 = [true, false, true] := by
  decide

/-- Thus an infinite path alternating SCC2 states forces W1 to the primitive
period-6 words 011101 or its shift 101011. -/
theorem scc2_forces_period6_words :
    ([false, true, true] ++ [true, false, true] =
      [false, true, true, true, false, true]) ∧
    ([true, false, true] ++ [false, true, true] =
      [true, false, true, false, true, true]) := by
  decide

/-! ## West-half-line lift of the SCC2 projected cycle -/

def next6 (t : Fin 6) : Fin 6 :=
  ⟨(t.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

def cPat (t : Fin 6) : Bool :=
  match t.val with
  | 0 => false | 1 => false | 2 => true | 3 => false | 4 => false | _ => true

def w1Pat (t : Fin 6) : Bool :=
  match t.val with
  | 0 => false | 1 => true | 2 => true | 3 => true | 4 => false | _ => true

def nextPat (A B : Fin 6 → Bool) : Fin 6 → Bool :=
  fun t => Bool.xor (B (next6 t)) (B t || A t)

def patPair : Nat → (Fin 6 → Bool) × (Fin 6 → Bool)
  | 0 => (cPat, w1Pat)
  | n + 1 => let p := patPair n; (p.2, nextPat p.1 p.2)

def wPat : Nat → Fin 6 → Bool
  | 0 => cPat
  | n + 1 => (patPair n).2

def state7 (t : Fin 6) : Nat := pack (fun j => wPat (j + 1) t) 7

theorem patPair_fst_eq_wPat : ∀ n : Nat, (patPair n).1 = wPat n
  | 0 => rfl
  | _ + 1 => rfl

def e1Pat (t : Fin 6) : Bool :=
  match t.val with
  | 0 => false | 1 => false | 2 => false | 3 => true | 4 => true | _ => false

/-- The center local Rule 30 equation is satisfied pointwise with the forced
E1 witness e1Pat, for the lifted west profile and center. -/
theorem scc2_west_lift_center_local :
    ∀ t : Fin 6,
      cPat (next6 t) = Bool.xor (w1Pat t) (cPat t || e1Pat t) := by
  decide

theorem scc2_west_lift_block_states :
    state7 ⟨0, by decide⟩ = 102 ∧ state7 ⟨3, by decide⟩ = 75 := by
  decide

/-- Every west position i≥1 of the lifted 6-periodic profile satisfies Rule 30
with center cPat and left neighbour W_{i+1}, right neighbour W_{i-1}. -/
theorem scc2_west_lift_rule30 (i : Nat) (hi : 1 ≤ i) (t : Fin 6) :
    wPat i (next6 t) =
      Bool.xor (wPat (i + 1) t) ((wPat i t) || (wPat (i - 1) t)) := by
  cases i with
  | zero => omega
  | succ k =>
    have h1 : wPat (k + 1) = (patPair k).2 := rfl
    have h2 : wPat (k + 2) = nextPat (patPair k).1 (patPair k).2 := rfl
    have hk : wPat k = (patPair k).1 := (patPair_fst_eq_wPat k).symm
    show wPat (k + 1) (next6 t) =
      Bool.xor (wPat (k + 2) t) ((wPat (k + 1) t) || (wPat k t))
    rw [h1, h2, hk]
    simp only [nextPat]
    cases hA : (patPair k).2 (next6 t) <;>
      cases hB : ((patPair k).2 t || (patPair k).1 t) <;>
      simp

/-! ## Explicit realization of center (001)^∞ in the SCC1 branch -/

/-- Rule 30 on a spatial cycle of length n, bit i = cell at position i. -/
def ringStep (n x : Nat) : Nat :=
  pack (fun i => r30 (bit x ((i + n - 1) % n)) (bit x (i % n))
                     (bit x ((i + 1) % n))) n

/-- The 12-bit row 001001111100 (positions 0..11, bit 0 = center) gives a
genuine spatially periodic two-sided Rule 30 orbit of temporal period 3 with
center 001 forever.  Its aligned 7-bit west profile is 0011111 (code 124),
which is in SCC1. -/
theorem actual_orbit_ring12_scc1 :
    ringStep 12 996 = 1086 ∧ ringStep 12 1086 = 3651 ∧
    ringStep 12 3651 = 996 ∧
    bit 996 0 = false ∧ bit 1086 0 = false ∧ bit 3651 0 = true ∧
    pack (fun j => bit 996 ((12 - (j + 1)) % 12)) 7 = 124 := by
  decide


end Rule30ArtifactAudit

#print axioms Rule30ArtifactAudit.word01_one_block_enumeration
#print axioms Rule30ArtifactAudit.word011_one_block_enumeration
#print axioms Rule30ArtifactAudit.word01_black_phase_states
#print axioms Rule30ArtifactAudit.word011_black_phase_states
#print axioms Rule30ArtifactAudit.s2_vertices_partition
#print axioms Rule30ArtifactAudit.s2_scc1_closed_and_strong
#print axioms Rule30ArtifactAudit.s2_scc2_strong_and_exits
#print axioms Rule30ArtifactAudit.s2_transients_lead_to_scc1
#print axioms Rule30ArtifactAudit.s2_edge_list_lengths
#print axioms Rule30ArtifactAudit.s1_scc_A_closed_and_strong
#print axioms Rule30ArtifactAudit.s1_scc_B_strong_with_exits
#print axioms Rule30ArtifactAudit.s1_scc_B_cycle_exits
#print axioms Rule30ArtifactAudit.scc1_all_satisfy_cond
#print axioms Rule30ArtifactAudit.pointwise_scc1_iff_counterexample
#print axioms Rule30ArtifactAudit.condW1_iff_zero_on_s2
#print axioms Rule30ArtifactAudit.scc2_condition_alternates
#print axioms Rule30ArtifactAudit.scc2_temporal_triples
#print axioms Rule30ArtifactAudit.scc2_forces_period6_words
#print axioms Rule30ArtifactAudit.scc2_west_lift_block_states
#print axioms Rule30ArtifactAudit.scc2_west_lift_center_local
#print axioms Rule30ArtifactAudit.scc2_west_lift_rule30
#print axioms Rule30ArtifactAudit.actual_orbit_ring12_scc1

/- Coordinator-added axiom audit for helper declarations. -/
#print axioms Rule30ArtifactAudit.patPair_fst_eq_wPat
