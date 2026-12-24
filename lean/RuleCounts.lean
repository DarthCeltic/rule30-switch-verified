import RuleComparison

/-!
# Exact distinct-word counts for the finite white-seam comparison

A path in `pathsFrom R previous n` is a length-`n` future E1 word whose
successive bits satisfy the Boolean relation `R`, starting at `previous`.
For all four compared rules, previous=`false` imposes no restriction on the
first bit.  Thus `interiorWords R n` is the exact E1/W1 word set on `n`
interior white-to-white ticks.  On a run whose last tick produces black,
`endingWords R n` flips the last bit, exactly as forced by
`white_center_determines_west`.

All lists are proved duplicate-free. Their lengths therefore count distinct
words, not merely generator outputs.

These are exact counts for the existential E1/E2 seam semantics. They are valid
upper bounds for full orbits, but not all are exact full-orbit counts: Rule 210
already excludes `1001` at length four (see `rule210_gap_three_trace`).
-/

namespace RuleComparison

/-- Allowed E1 relation for Rules 90 and 150: every transition. -/
def Rall (_previous _next : Bool) : Bool := true

/-- Allowed E1 relation for Rule 210: no `1 -> 1`. -/
def R210 (previous next : Bool) : Bool := !(previous && next)

/-- Allowed E1 relation for Rule 30: no `1 -> 0`. -/
def R30 (previous next : Bool) : Bool := !previous || next

theorem Rall_rule90 (previous next : Bool) :
    Rall previous next = true ↔ ∃ q, rule90 false previous q = next := by
  cases previous <;> cases next <;> decide

theorem Rall_rule150 (previous next : Bool) :
    Rall previous next = true ↔ ∃ q, rule150 false previous q = next := by
  cases previous <;> cases next <;> decide

theorem R210_rule210 (previous next : Bool) :
    R210 previous next = true ↔ ∃ q, rule210 false previous q = next := by
  cases previous <;> cases next <;> decide

theorem R30_rule30 (previous next : Bool) :
    R30 previous next = true ↔ ∃ q, rule30 false previous q = next := by
  cases previous <;> cases next <;> decide

/-- Generate every future path satisfying `R`, with false branches first. -/
def pathsFrom (R : Bool → Bool → Bool) (previous : Bool) : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (if R previous false then (pathsFrom R false n).map (List.cons false) else []) ++
      (if R previous true then (pathsFrom R true n).map (List.cons true) else [])

/-- The chain relation starting at the bit immediately before a word. -/
def ChainFrom (R : Bool → Bool → Bool) (previous : Bool) : List Bool → Prop
  | [] => True
  | next :: rest => R previous next = true ∧ ChainFrom R next rest

theorem mem_pathsFrom (R : Bool → Bool → Bool) (previous : Bool) (n : Nat)
    (word : List Bool) :
    word ∈ pathsFrom R previous n ↔ word.length = n ∧ ChainFrom R previous word := by
  induction n generalizing previous word with
  | zero =>
      cases word <;> simp [pathsFrom, ChainFrom]
  | succ n ih =>
      cases word with
      | nil => simp [pathsFrom, ChainFrom]
      | cons next rest =>
          cases next <;>
            simp [pathsFrom, ChainFrom, ih, List.mem_map] <;> tauto

/-- Mapping `List.cons a` preserves duplicate-freeness. -/
theorem nodup_cons_map {a : Bool} {xs : List (List Bool)} (h : xs.Nodup) :
    (xs.map (List.cons a)).Nodup := by
  apply h.map
  intro u v huv
  exact (List.cons.inj huv).2

/-- The false-headed and true-headed path lists are disjoint. -/
theorem disjoint_cons_false_true (xs ys : List (List Bool)) :
    (xs.map (List.cons false)).Disjoint (ys.map (List.cons true)) := by
  rw [List.disjoint_left]
  intro u hu hv
  rw [List.mem_map] at hu hv
  obtain ⟨u', _hu', rfl⟩ := hu
  obtain ⟨v', _hv', h_eq⟩ := hv
  simp at h_eq

/-- Path generation never duplicates a word. -/
theorem nodup_pathsFrom (R : Bool → Bool → Bool) (previous : Bool) (n : Nat) :
    (pathsFrom R previous n).Nodup := by
  induction n generalizing previous with
  | zero => simp [pathsFrom]
  | succ n ih =>
      by_cases hfalse : R previous false = true <;>
      by_cases htrue : R previous true = true <;>
        simp [pathsFrom, hfalse, htrue, nodup_cons_map, ih, List.nodup_append]

/-- Flip the head of a list. -/
def flipHead : List Bool → List Bool
  | [] => []
  | b :: rest => (!b) :: rest

theorem flipHead_flipHead (word : List Bool) : flipHead (flipHead word) = word := by
  cases word <;> simp [flipHead]

/-- Flip the last bit without changing any earlier bit. -/
def flipLast (word : List Bool) : List Bool := (flipHead word.reverse).reverse

theorem flipLast_flipLast (word : List Bool) : flipLast (flipLast word) = word := by
  simp [flipLast, flipHead_flipHead]

theorem flipLast_injective : Function.Injective flipLast := by
  exact Function.LeftInverse.injective flipLast_flipLast

/-- Exact interior white-to-white W1 word list under seam semantics. -/
def interiorWords (R : Bool → Bool → Bool) (n : Nat) : List (List Bool) :=
  pathsFrom R false n

/-- Exact seam W1 word list when the last of `n` white ticks produces black. -/
def endingWords (R : Bool → Bool → Bool) (n : Nat) : List (List Bool) :=
  (pathsFrom R false n).map flipLast

theorem nodup_interiorWords (R : Bool → Bool → Bool) (n : Nat) :
    (interiorWords R n).Nodup := by
  exact nodup_pathsFrom R false n

theorem nodup_endingWords (R : Bool → Bool → Bool) (n : Nat) :
    (endingWords R n).Nodup := by
  exact (nodup_pathsFrom R false n).map flipLast_injective

theorem length_endingWords (R : Bool → Bool → Bool) (n : Nat) :
    (endingWords R n).length = (interiorWords R n).length := by
  simp [endingWords, interiorWords]

/-- Rules 90 and 150 have `2^n` distinct interior and ending-black W1 words. -/
theorem all_transition_seam_word_counts (n : Nat) :
    (interiorWords Rall n).length = 2 ^ n ∧
    (endingWords Rall n).length = 2 ^ n := by
  have h : ∀ previous n, (pathsFrom Rall previous n).length = 2 ^ n := by
    intro previous n
    induction n generalizing previous with
    | zero => simp [pathsFrom]
    | succ n ih =>
        simp [pathsFrom, Rall, ih, pow_succ]
        omega
  exact ⟨by simpa [interiorWords] using h false n,
    by simp [length_endingWords, interiorWords, h false n]⟩

/-- Rule 210 has Fibonacci `fib(n+2)` distinct interior and ending-black W1
words, with `fib 0 = 0`, `fib 1 = 1`. -/
theorem rule210_seam_word_counts (n : Nat) :
    (interiorWords R210 n).length = Nat.fib (n + 2) ∧
    (endingWords R210 n).length = Nat.fib (n + 2) := by
  have h : ∀ n,
      (pathsFrom R210 false n).length = Nat.fib (n + 2) ∧
      (pathsFrom R210 true n).length = Nat.fib (n + 1) := by
    intro n
    induction n with
    | zero => simp [pathsFrom, Nat.fib]
    | succ n ih =>
        constructor
        · simp [pathsFrom, R210, ih.1, ih.2]
          rw [Nat.fib_add_two (n := n + 1)]
          have hnn : n + 1 + 1 = n + 2 := by omega
          rw [hnn]
          omega
        · simp [pathsFrom, R210, ih.1]
  exact ⟨by simpa [interiorWords] using (h n).1,
    by simp [length_endingWords, interiorWords, (h n).1]⟩

/-- Rule 30 has exactly `n+1` distinct interior and ending-black W1 words. -/
theorem rule30_seam_word_counts (n : Nat) :
    (interiorWords R30 n).length = n + 1 ∧
    (endingWords R30 n).length = n + 1 := by
  have h : ∀ n,
      (pathsFrom R30 false n).length = n + 1 ∧
      (pathsFrom R30 true n).length = 1 := by
    intro n
    induction n with
    | zero => simp [pathsFrom]
    | succ n ih =>
        constructor
        · simp [pathsFrom, R30, ih.1, ih.2]
        · simp [pathsFrom, R30, ih.2]
  exact ⟨by simpa [interiorWords] using (h n).1,
    by simp [length_endingWords, interiorWords, (h n).1]⟩

end RuleComparison

#print axioms RuleComparison.Rall_rule90
#print axioms RuleComparison.Rall_rule150
#print axioms RuleComparison.R210_rule210
#print axioms RuleComparison.R30_rule30
#print axioms RuleComparison.mem_pathsFrom
#print axioms RuleComparison.nodup_cons_map
#print axioms RuleComparison.disjoint_cons_false_true
#print axioms RuleComparison.nodup_pathsFrom
#print axioms RuleComparison.flipHead_flipHead
#print axioms RuleComparison.flipLast_flipLast
#print axioms RuleComparison.flipLast_injective
#print axioms RuleComparison.nodup_interiorWords
#print axioms RuleComparison.nodup_endingWords
#print axioms RuleComparison.length_endingWords
#print axioms RuleComparison.all_transition_seam_word_counts
#print axioms RuleComparison.rule210_seam_word_counts
#print axioms RuleComparison.rule30_seam_word_counts
