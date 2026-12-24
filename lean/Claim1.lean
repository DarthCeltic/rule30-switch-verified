import Mathlib

/-!
# Rule 30: the white-run seam laws and their exact string bound

The first section uses only the two seam equations.  In particular `Q` (the
second east bit, usually called `E2`) is completely arbitrary.  The second
section gives a purely combinatorial enumeration of the strings satisfying
the ratchet condition.
-/

namespace Rule30WhiteRun

variable {c W E Q : ℕ → Bool}

/-- The center seam equation, with `W = W1` and `E = E1`. -/
abbrev CenterSeam (c W E : ℕ → Bool) : Prop :=
  ∀ s, c (s + 1) = xor (W s) (c s || E s)

/-- The east seam equation; `Q` is `E2`. -/
abbrev EastSeam (c E Q : ℕ → Bool) : Prop :=
  ∀ s, E (s + 1) = xor (c s) (E s || Q s)

/-- On a white center cell, the next east bit is the old east bit OR an
arbitrary `E2` bit. -/
theorem east_step
    (hE : EastSeam c E Q) {t w k : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false) (hk : k < w) :
    E (t + k) ≤ E (t + k + 1) := by
  rw [hE (t + k), hwhite k hk]
  cases E (t + k) <;> simp

/-- East bits are nondecreasing throughout a white run, including the bit at
its right endpoint. -/
theorem east_mono
    (hE : EastSeam c E Q) {t w i j : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false)
    (hij : i ≤ j) (hjw : j ≤ w) :
    E (t + i) ≤ E (t + j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
      exact le_trans (ih (by omega)) (east_step hE hwhite (by omega))

/-- Before the last cell of a white run, white-to-white center evolution
forces `W1 = E1`. -/
theorem west_eq_east
    (hC : CenterSeam c W E) {t w k : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false)
    (hk : k + 1 < w) :
    W (t + k) = E (t + k) := by
  have h := hC (t + k)
  rw [hwhite k (by omega)] at h
  rw [show t + k + 1 = t + (k + 1) by omega, hwhite (k + 1) hk] at h
  cases hW : W (t + k) <;> cases hEk : E (t + k) <;>
    simp [hW, hEk] at h ⊢

/-- At the last white cell, the following black center cell forces the last
west bit to be the complement of the current east bit. -/
theorem west_last
    (hC : CenterSeam c W E) {t w : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false)
    (hblack : c (t + w) = true) (hw : 0 < w) :
    W (t + (w - 1)) = !E (t + (w - 1)) := by
  have h := hC (t + (w - 1))
  rw [hwhite (w - 1) (by omega)] at h
  rw [show t + (w - 1) + 1 = t + w by omega, hblack] at h
  cases hW : W (t + (w - 1)) <;> cases hE : E (t + (w - 1)) <;>
    simp [hW, hE] at h ⊢

/-- Adjacent west bits before the final one form a nondecreasing prefix. -/
theorem west_step
    (hC : CenterSeam c W E) (hE : EastSeam c E Q) {t w k : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false)
    (hk : k + 2 < w) :
    W (t + k) ≤ W (t + k + 1) := by
  calc
    W (t + k) = E (t + k) := west_eq_east hC hwhite (by omega)
    _ ≤ E (t + k + 1) := east_step hE hwhite (by omega)
    _ = E (t + (k + 1)) := by rw [show t + k + 1 = t + (k + 1) by omega]
    _ = W (t + (k + 1)) := (west_eq_east hC hwhite (by omega)).symm
    _ = W (t + k + 1) := by rw [show t + (k + 1) = t + k + 1 by omega]

/-- The final ratchet inequality.  The hypothesis `2 ≤ w` is essential: for
`w = 1` the displayed penultimate index would underflow to `t - 1` in the
informal statement. -/
theorem west_boundary
    (hC : CenterSeam c W E) (hE : EastSeam c E Q) {t w : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false)
    (hblack : c (t + w) = true) (hw : 2 ≤ w) :
    W (t + (w - 2)) ≤ !W (t + (w - 1)) := by
  calc
    W (t + (w - 2)) = E (t + (w - 2)) :=
      west_eq_east hC hwhite (by omega)
    _ ≤ E (t + (w - 2) + 1) := east_step hE hwhite (by omega)
    _ = E (t + (w - 1)) := by rw [show t + (w - 2) + 1 = t + (w - 1) by omega]
    _ = !W (t + (w - 1)) := by rw [west_last hC hwhite hblack (by omega)]; simp

/-- The west bits in increasing time order. -/
def westWord (W : ℕ → Bool) (t : ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => W t :: westWord W (t + 1) n

@[simp] theorem westWord_length (W : ℕ → Bool) (t n : ℕ) :
    (westWord W t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [westWord, ih]

/-- A list ratchet: all adjacent comparisons except the last are ordinary
`≤`; the last compares the penultimate bit with the complement of the last
bit.  Lists of lengths zero and one are unrestricted. -/
def Ratchet : List Bool → Prop
  | [] => True
  | [_] => True
  | [a, b] => a ≤ !b
  | a :: b :: c :: rest => (a ≤ b) ∧ Ratchet (b :: c :: rest)

/-- Dropping an initial zero leaves exactly the same ratchet condition. -/
@[simp] theorem ratchet_false_cons (xs : List Bool) :
    Ratchet (false :: xs) ↔ Ratchet xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
      cases xs with
      | nil => cases a <;> simp [Ratchet]
      | cons b xs => simp [Ratchet]

/-- The seam laws imply precisely the list ratchet condition on the west
word.  The `w = 1` case is handled separately and imposes no extra relation
to a nonexistent penultimate bit. -/
theorem westWord_ratchet
    (hC : CenterSeam c W E) (hE : EastSeam c E Q) {t w : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false)
    (hblack : c (t + w) = true) (hw : 0 < w) :
    Ratchet (westWord W t w) := by
  induction w generalizing t with
  | zero => omega
  | succ w ih =>
      cases w with
      | zero => simp [westWord, Ratchet]
      | succ w =>
          cases w with
          | zero =>
              change Ratchet [W t, W (t + 1)]
              rw [Ratchet.eq_3]
              simpa using west_boundary hC hE hwhite hblack (by omega)
          | succ w =>
              change Ratchet (W t :: W (t + 1) :: W (t + 2) ::
                westWord W (t + 3) w)
              rw [Ratchet.eq_4]
              constructor
              · simpa using west_step hC hE hwhite (k := 0) (by omega)
              · have htail : Ratchet (westWord W (t + 1) (w + 2)) := by
                  apply ih
                  · intro i hi
                    have h := hwhite (i + 1) (by omega)
                    rw [show (t + 1) + i = t + (i + 1) by omega]
                    exact h
                  · rw [show (t + 1) + (w + 2) = t + (w + 3) by omega]
                    exact hblack
                  · omega
                simpa [westWord] using htail

/-- The unique ratchet string of positive length whose bits are all one
except for a final zero. -/
def canonical (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

@[simp] theorem canonical_length (n : ℕ) : (canonical n).length = n + 1 := by
  simp [canonical]

theorem ratchet_canonical (n : ℕ) : Ratchet (canonical n) := by
  induction n with
  | zero => simp [canonical, Ratchet]
  | succ n ih =>
      cases n with
      | zero => simp [canonical, Ratchet]
      | succ n =>
          cases n with
          | zero => simp [canonical, Ratchet.eq_4, Ratchet.eq_3]
          | succ n =>
              change Ratchet (true :: true :: true ::
                (List.replicate n true ++ [false]))
              rw [Ratchet.eq_4]
              refine ⟨le_rfl, ?_⟩
              simpa only [canonical, List.replicate_succ, List.cons_append,
                List.nil_append] using ih

/-- A nonempty-tail ratchet string beginning with one is canonical. -/
theorem eq_canonical_of_ratchet_true_cons :
    ∀ xs : List Bool, Ratchet (true :: xs) → xs ≠ [] →
      true :: xs = canonical xs.length := by
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
      intro h _
      cases xs with
      | nil =>
          have hfalse : ¬ ((true : Bool) ≤ false) := by decide
          cases a <;> simp [Ratchet, canonical, hfalse] at h ⊢
      | cons b rest =>
          have ha : a = true := by
            have hfalse : ¬ ((true : Bool) ≤ false) := by decide
            cases a <;> simp [Ratchet, hfalse] at h ⊢
          subst a
          have h' : (true ≤ true) ∧ Ratchet (true :: b :: rest) := by
            simpa [Ratchet] using h
          have hi := ih h'.2 (by simp)
          simpa [canonical, List.replicate_succ] using
            congrArg (List.cons true) hi

/-- A candidate list of length `w + 1`.  Prepending zero preserves all
candidates; there is just one additional candidate beginning with one. -/
def candidates : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (candidates n).map (List.cons false) ++
      (if n = 0 then [[true]] else [canonical n])

@[simp] theorem candidates_length (n : ℕ) : (candidates n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [candidates, List.length_append, List.length_map, ih]
      split <;> simp

/-- Every candidate has the ratchet property and the advertised length. -/
theorem mem_candidates_sound {n : ℕ} {s : List Bool}
    (h : s ∈ candidates n) : Ratchet s ∧ s.length = n := by
  induction n generalizing s with
  | zero =>
      simp [candidates] at h
      subst s
      exact ⟨trivial, rfl⟩
  | succ n ih =>
      simp only [candidates, List.mem_append, List.mem_map] at h
      rcases h with ⟨u, hu, rfl⟩ | h
      · have hu' := ih hu
        exact ⟨(ratchet_false_cons u).2 hu'.1, by simp [hu'.2]⟩
      · split at h
        · rename_i hn
          subst n
          simp at h
          subst s
          simp [Ratchet]
        · simp at h
          subst s
          exact ⟨ratchet_canonical n, canonical_length n⟩

/-- Every ratchet string of length `n` occurs in the candidate list. -/
theorem mem_candidates_complete {n : ℕ} {s : List Bool}
    (hr : Ratchet s) (hl : s.length = n) : s ∈ candidates n := by
  induction n generalizing s with
  | zero =>
      cases s with
      | nil => simp [candidates]
      | cons a s => simp at hl
  | succ n ih =>
      cases s with
      | nil => simp at hl
      | cons a s =>
          cases a with
          | false =>
              simp only [candidates, List.mem_append]
              left
              apply List.mem_map.mpr
              refine ⟨s, ?_, rfl⟩
              apply ih
              · exact (ratchet_false_cons s).1 hr
              · simpa using hl
          | true =>
              simp only [candidates, List.mem_append]
              right
              have hls : s.length = n := by simpa using hl
              by_cases hn : n = 0
              · subst n
                cases s with
                | nil => simp
                | cons b s => simp_all
              · have hsne : s ≠ [] := by
                  intro hs
                  subst s
                  simp at hls
                  omega
                have heq := eq_canonical_of_ratchet_true_cons s hr hsne
                simp [hn]
                simpa [hls] using heq

@[simp] theorem mem_candidates_iff {n : ℕ} {s : List Bool} :
    s ∈ candidates n ↔ Ratchet s ∧ s.length = n :=
  ⟨mem_candidates_sound, fun h => mem_candidates_complete h.1 h.2⟩

/-- The recursive zero-headed block and the new one-headed string are
disjoint, so the candidate list has no duplicates. -/
theorem candidates_nodup (n : ℕ) : (candidates n).Nodup := by
  induction n with
  | zero => simp [candidates]
  | succ n ih =>
      simp only [candidates]
      apply List.Nodup.append
      · apply ih.map
        intro a b h
        simpa using h
      · split <;> simp
      · intro s hsLeft hsRight
        simp only [List.mem_map] at hsLeft
        rcases hsLeft with ⟨u, hu, rfl⟩
        split at hsRight
        · simp at hsRight
        · rename_i hn
          simp at hsRight
          cases n with
          | zero => exact hn rfl
          | succ n => simp [canonical, List.replicate_succ] at hsRight

/-- The exact finite set of ratchet strings of each length. -/
def candidateSet (n : ℕ) : Finset (List Bool) := (candidates n).toFinset

@[simp] theorem mem_candidateSet {n : ℕ} {s : List Bool} :
    s ∈ candidateSet n ↔ Ratchet s ∧ s.length = n := by
  simp [candidateSet]

/-- Thus the actual west word on every such white run belongs to the explicit
finite set of `w + 1` candidates. -/
theorem westWord_mem_candidateSet
    (hC : CenterSeam c W E) (hE : EastSeam c E Q) {t w : ℕ}
    (hwhite : ∀ i < w, c (t + i) = false)
    (hblack : c (t + w) = true) (hw : 0 < w) :
    westWord W t w ∈ candidateSet w := by
  rw [mem_candidateSet]
  exact ⟨westWord_ratchet hC hE hwhite hblack hw, westWord_length W t w⟩

/-- There are exactly `w + 1` ratchet strings of length `w`. -/
theorem candidateSet_card (n : ℕ) : (candidateSet n).card = n + 1 := by
  change (candidates n).toFinset.card = n + 1
  rw [List.toFinset_card_of_nodup (candidates_nodup n), candidates_length]

/-- In particular there are at most `w + 1` ratchet strings of length `w`. -/
theorem candidateSet_card_le (n : ℕ) : (candidateSet n).card ≤ n + 1 :=
  (candidateSet_card n).le

#print axioms east_step
#print axioms east_mono
#print axioms west_eq_east
#print axioms west_last
#print axioms west_step
#print axioms west_boundary
#print axioms westWord_length
#print axioms ratchet_false_cons
#print axioms westWord_ratchet
#print axioms canonical_length
#print axioms ratchet_canonical
#print axioms eq_canonical_of_ratchet_true_cons
#print axioms candidates_length
#print axioms mem_candidates_sound
#print axioms mem_candidates_complete
#print axioms mem_candidates_iff
#print axioms candidates_nodup
#print axioms mem_candidateSet
#print axioms westWord_mem_candidateSet
#print axioms candidateSet_card
#print axioms candidateSet_card_le

end Rule30WhiteRun
