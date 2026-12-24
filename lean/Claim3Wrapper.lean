import Claim1
import Claim2
import Claim3
import TighterBound
import RuleCounts

open Matrix Filter Topology
open scoped BigOperators

namespace Rule30Claim3

/-- Boolean center prefix, including the lookahead bit `c N`. -/
def centerList (c : ℕ → Bool) (N : ℕ) : List Bool :=
  (List.range (N + 1)).map c

/-- Boolean `W1` prefix of an actual space-time configuration. -/
def actualTrace (x : ℕ → ℤ → Bool) (N : ℕ) : List Bool :=
  (List.range N).map (fun t => x t (-1))

@[simp] lemma centerList_succ (c : ℕ → Bool) (N : ℕ) :
    centerList c (N + 1) = centerList c N ++ [c (N + 1)] := by
  simp [centerList, List.range_succ, List.map_append]

@[simp] lemma centerList_length (c : ℕ → Bool) (N : ℕ) :
    (centerList c N).length = N + 1 := by simp [centerList]

@[simp] lemma actualTrace_length (x : ℕ → ℤ → Bool) (N : ℕ) :
    (actualTrace x N).length = N := by simp [actualTrace]

/-- The two states used by the exact white/black block transfer. -/
inductive Mode where
  | free
  | restricted
  deriving DecidableEq, Repr

open Mode

/-- A partial final segment after the complete `0^w 1^b` blocks. -/
inductive Tail where
  | done (last : Bool)
  | white (w : ℕ)
  | whiteBlack (w b : ℕ)
  deriving DecidableEq, Repr

open Tail

def blockCenter (p : ℕ × ℕ) : List Bool :=
  List.replicate p.1 false ++ List.replicate p.2 true

def blocksCenter (ps : List (ℕ × ℕ)) : List Bool :=
  (ps.map blockCenter).flatten

def blocksLength (ps : List (ℕ × ℕ)) : ℕ :=
  (ps.map (fun p => p.1 + p.2)).sum

def tailCenter : Tail → List Bool
  | done b => [b]
  | white w => List.replicate w false
  | whiteBlack w b => List.replicate w false ++ List.replicate b true

/-- Number of `W1` ticks in the partial tail, excluding its center lookahead. -/
def tailLength : Tail → ℕ
  | done _ => 0
  | white w => w - 1
  | whiteBlack w b => w + b - 1

/-- A verified decomposition of `c 0 ... c N` into leading black cells,
complete white/black blocks, and one partial tail.  The final `done` variant
also covers the no-white/all-black case, including its arbitrary lookahead. -/
structure Decomp (c : ℕ → Bool) (N : ℕ) where
  lead : ℕ
  blocks : List (ℕ × ℕ)
  tail : Tail
  blocks_valid : ∀ p ∈ blocks, 1 ≤ p.1 ∧ 1 ≤ p.2
  center_eq : centerList c N =
    List.replicate lead true ++ blocksCenter blocks ++ tailCenter tail
  total : lead + blocksLength blocks + tailLength tail = N
  done_true_only : tail = done true → blocks = []
  white_pos : ∀ w, tail = white w → 1 ≤ w
  whiteBlack_pos : ∀ w b, tail = whiteBlack w b → 1 ≤ w ∧ 1 ≤ b

/-- Base case: the one-bit center list is a leading-empty `done` decomposition. -/
def decompZero (c : ℕ → Bool) : Decomp c 0 where
  lead := 0
  blocks := []
  tail := done (c 0)
  blocks_valid := by simp
  center_eq := by simp [centerList, blocksCenter, tailCenter]
  total := by simp [blocksLength, tailLength]
  done_true_only := by simp
  white_pos := by simp
  whiteBlack_pos := by simp

/-- Append one observed center bit to a verified decomposition. -/
def decompSucc {c : ℕ → Bool} {N : ℕ} (D : Decomp c N) : Decomp c (N + 1) := by
  cases ht : D.tail with
  | done last =>
      cases last with
      | false =>
          cases hnext : c (N + 1) with
          | false =>
              exact {
                lead := D.lead, blocks := D.blocks, tail := white 2
                blocks_valid := D.blocks_valid
                center_eq := by
                  rw [centerList_succ, D.center_eq, ht, hnext]
                  simp [tailCenter, List.append_assoc]
                total := by
                  have h := D.total
                  rw [ht] at h
                  simp [tailLength] at h ⊢
                  omega
                done_true_only := by intro h; cases h
                white_pos := by simp
                whiteBlack_pos := by simp }
          | true =>
              exact {
                lead := D.lead, blocks := D.blocks, tail := whiteBlack 1 1
                blocks_valid := D.blocks_valid
                center_eq := by
                  rw [centerList_succ, D.center_eq, ht, hnext]
                  simp [tailCenter, List.append_assoc]
                total := by
                  have h := D.total
                  rw [ht] at h
                  simp [tailLength] at h ⊢
                  omega
                done_true_only := by intro h; cases h
                white_pos := by simp
                whiteBlack_pos := by simp }
      | true =>
          have hb : D.blocks = [] := D.done_true_only ht
          cases hnext : c (N + 1) with
          | false =>
              exact {
                lead := D.lead + 1, blocks := D.blocks, tail := white 1
                blocks_valid := D.blocks_valid
                center_eq := by
                  rw [centerList_succ, D.center_eq, ht, hnext, hb]
                  simp [tailCenter, blocksCenter, List.replicate_add, List.append_assoc]
                total := by
                  have h := D.total
                  rw [ht] at h
                  simp [tailLength, hb] at h ⊢
                  omega
                done_true_only := by intro h; cases h
                white_pos := by simp
                whiteBlack_pos := by simp }
          | true =>
              exact {
                lead := D.lead + 1, blocks := D.blocks, tail := done true
                blocks_valid := D.blocks_valid
                center_eq := by
                  rw [centerList_succ, D.center_eq, ht, hnext, hb]
                  simp [tailCenter, blocksCenter, List.replicate_add, List.append_assoc]
                total := by
                  have h := D.total
                  rw [ht] at h
                  simp [tailLength, hb] at h ⊢
                  omega
                done_true_only := by intro _; exact hb
                white_pos := by simp
                whiteBlack_pos := by simp }
  | white w =>
      have hw : 1 ≤ w := D.white_pos w ht
      cases hnext : c (N + 1) with
      | false =>
          exact {
            lead := D.lead, blocks := D.blocks, tail := white (w + 1)
            blocks_valid := D.blocks_valid
            center_eq := by
              rw [centerList_succ, D.center_eq, ht, hnext]
              simp [tailCenter, List.replicate_add, List.append_assoc]
            total := by
              have h := D.total
              rw [ht] at h
              simp [tailLength] at h ⊢
              omega
            done_true_only := by intro h; cases h
            white_pos := by simp
            whiteBlack_pos := by simp }
      | true =>
          exact {
            lead := D.lead, blocks := D.blocks, tail := whiteBlack w 1
            blocks_valid := D.blocks_valid
            center_eq := by
              rw [centerList_succ, D.center_eq, ht, hnext]
              simp [tailCenter, List.append_assoc]
            total := by
              have h := D.total
              rw [ht] at h
              simp [tailLength] at h ⊢
              omega
            done_true_only := by intro h; cases h
            white_pos := by simp
            whiteBlack_pos := by
              intro u v h
              cases h
              exact ⟨hw, by decide⟩ }
  | whiteBlack w b =>
      have hb : 1 ≤ b := (D.whiteBlack_pos w b ht).2
      cases hnext : c (N + 1) with
      | false =>
          exact {
            lead := D.lead, blocks := D.blocks ++ [(w, b)], tail := done false
            blocks_valid := by
              intro p hp
              rw [List.mem_append] at hp
              rcases hp with hp | hp
              · exact D.blocks_valid p hp
              · simp at hp
                subst p
                exact ⟨(D.whiteBlack_pos w b ht).1, hb⟩
            center_eq := by
              rw [centerList_succ, D.center_eq, ht, hnext]
              simp [tailCenter, blocksCenter, blockCenter, List.append_assoc]
            total := by
              have h := D.total
              rw [ht] at h
              simp [tailLength, blocksLength] at h ⊢
              omega
            done_true_only := by intro h; cases h
            white_pos := by simp
            whiteBlack_pos := by simp }
      | true =>
          exact {
            lead := D.lead, blocks := D.blocks, tail := whiteBlack w (b + 1)
            blocks_valid := D.blocks_valid
            center_eq := by
              rw [centerList_succ, D.center_eq, ht, hnext]
              simp [tailCenter, List.replicate_add, List.append_assoc]
            total := by
              have h := D.total
              rw [ht] at h
              simp [tailLength] at h ⊢
              omega
            done_true_only := by intro h; cases h
            white_pos := by simp
            whiteBlack_pos := by
              intro u v h
              cases h
              exact ⟨(D.whiteBlack_pos w b ht).1, by omega⟩ }

/-- Every center prefix has a verified block decomposition. -/
theorem existsDecomp (c : ℕ → Bool) (N : ℕ) : Nonempty (Decomp c N) := by
  induction N with
  | zero => exact ⟨decompZero c⟩
  | succ N ih => exact ⟨decompSucc ih.some⟩

/-- The canonical formal center-to-block map. -/
noncomputable def centerToBlocks (c : ℕ → Bool) (N : ℕ) : Decomp c N :=
  (existsDecomp c N).some



/-- The unique ratchet white word ending in one: `0^(w-1) 1`. -/
def baseWhite (w : ℕ) : List Bool :=
  List.replicate (w - 1) false ++ [true]

/-- A terminal-zero ratchet word `0^j 1^(w-1-j) 0`. -/
def midWhite (w j : ℕ) : List Bool :=
  List.replicate j false ++ List.replicate (w - 1 - j) true ++ [false]

/-- Terminal-zero words admitted from each initial state. -/
def midWhites (w : ℕ) (m : Mode) : List (List Bool) :=
  match m with
  | free => midWhite w 0 :: (List.range (w - 1)).map (fun j => midWhite w (j + 1))
  | restricted =>
      if w = 1 then [] else (List.range (w - 1)).map (fun j => midWhite w (j + 1))

/-- All white words admitted from a state. -/
def selectWhites (w : ℕ) (m : Mode) : List (List Bool) :=
  baseWhite w :: midWhites w m

/-- West bits during the black part of a complete block, ending in white. -/
def blackSuffix (b : ℕ) : List Bool :=
  List.replicate (b - 1) false ++ [true]

/-- Local west words and next-state labels of one complete block.  Every
`midWhite` ends in zero, so an isolated black relays to `restricted`; the
single `baseWhite` relays to `free`.  Longer black runs reset to `free`. -/
def blockEntries (w b : ℕ) (m : Mode) : List (List Bool × Mode) :=
  if b = 1 then
    (baseWhite w ++ blackSuffix b, free) ::
      (midWhites w m).map (fun white => (white ++ blackSuffix b, restricted))
  else
    (selectWhites w m).map (fun white => (white ++ blackSuffix b, free))

@[simp] lemma baseWhite_length (w : ℕ) (hw : 1 ≤ w) :
    (baseWhite w).length = w := by
  simp [baseWhite, Nat.sub_add_cancel hw]

@[simp] lemma midWhite_length (w j : ℕ) (hw : 1 ≤ w) (hj : j ≤ w - 1) :
    (midWhite w j).length = w := by
  simp [midWhite]
  omega

@[simp] lemma midWhites_length (w : ℕ) (m : Mode) (hw : 1 ≤ w) :
    (midWhites w m).length = w - (if m = restricted then 1 else 0) := by
  cases m <;> simp [midWhites, hw, Nat.sub_add_cancel hw]
  · by_cases h : w = 1 <;> simp [h]

@[simp] lemma midWhites_free_length (w : ℕ) (hw : 1 ≤ w) :
    (midWhites w free).length = w := by
  simp [midWhites, Nat.sub_add_cancel hw]

@[simp] lemma midWhites_restricted_length (w : ℕ) (hw : 1 ≤ w) :
    (midWhites w restricted).length = w - 1 := by
  by_cases h : w = 1 <;> simp [midWhites, h]

@[simp] lemma selectWhites_free_length (w : ℕ) (hw : 1 ≤ w) :
    (selectWhites w free).length = w + 1 := by
  simp [selectWhites, midWhites_free_length w hw]

@[simp] lemma selectWhites_restricted_length (w : ℕ) (hw : 1 ≤ w) :
    (selectWhites w restricted).length = w := by
  simp [selectWhites, midWhites_restricted_length w hw, Nat.sub_add_cancel hw]


@[simp] lemma filter_map_mode {α : Type} (xs : List α) (f : α → List Bool) (m : Mode) :
    (xs.map (fun x => (f x, m))).filter (fun e => e.2 = m) = xs.map (fun x => (f x, m)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

@[simp] lemma filter_map_mode_ne {α : Type} (xs : List α) (f : α → List Bool) (m n : Mode)
    (h : m ≠ n) :
    (xs.map (fun x => (f x, m))).filter (fun e => e.2 = n) = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [h, ih]

@[simp] lemma blockEntries_isolated_free_length (w : ℕ) (m : Mode) (hw : 1 ≤ w) :
    ((blockEntries w 1 m).filter (fun e => e.2 = free)).length = 1 := by
  simp [blockEntries]

@[simp] lemma blockEntries_isolated_restricted_length (w : ℕ) (m : Mode) (hw : 1 ≤ w) :
    ((blockEntries w 1 m).filter (fun e => e.2 = restricted)).length =
      (midWhites w m).length := by
  simp [blockEntries]

@[simp] lemma blockEntries_long_free_length (w b : ℕ) (m : Mode)
    (hw : 1 ≤ w) (hb : 2 ≤ b) :
    ((blockEntries w b m).filter (fun e => e.2 = free)).length =
      (selectWhites w m).length := by
  have hb1 : b ≠ 1 := by omega
  simp [blockEntries, hb1]

@[simp] lemma blockEntries_long_restricted_length (w b : ℕ) (m : Mode)
    (hw : 1 ≤ w) (hb : 2 ≤ b) :
    ((blockEntries w b m).filter (fun e => e.2 = restricted)).length = 0 := by
  have hb1 : b ≠ 1 := by omega
  simp [blockEntries, hb1]

#print axioms Rule30Claim3.baseWhite_length
#print axioms Rule30Claim3.midWhite_length
#print axioms Rule30Claim3.midWhites_length
#print axioms Rule30Claim3.midWhites_free_length
#print axioms Rule30Claim3.midWhites_restricted_length
#print axioms Rule30Claim3.selectWhites_free_length
#print axioms Rule30Claim3.selectWhites_restricted_length
#print axioms Rule30Claim3.blockEntries_isolated_free_length
#print axioms Rule30Claim3.blockEntries_isolated_restricted_length
#print axioms Rule30Claim3.blockEntries_long_free_length
#print axioms Rule30Claim3.blockEntries_long_restricted_length

#print axioms Rule30Claim3.selectWhites_free_length
#print axioms Rule30Claim3.selectWhites_restricted_length


/-- One step of the block-level projected word generator. -/
def stepEntries (w b : ℕ) (entries : List (List Bool × Mode)) :
    List (List Bool × Mode) :=
  entries.flatMap (fun e =>
    (blockEntries w b e.2).map (fun cell => (e.1 ++ cell.1, cell.2)))

/-- Process complete blocks from left to right, starting from an arbitrary
collection of already generated entries. -/
def processEntries : List (ℕ × ℕ) → List (List Bool × Mode) → List (List Bool × Mode)
  | [], entries => entries
  | p :: ps, entries => processEntries ps (stepEntries p.1 p.2 entries)

/-- Projected words after processing a list of complete blocks in chronological
order. -/
def nfaEntries (ps : List (ℕ × ℕ)) (m : Mode) : List (List Bool × Mode) :=
  processEntries ps [([], m)]

/-- Number of generated words ending in a given state. -/
def countMode (entries : List (List Bool × Mode)) (m : Mode) : ℕ :=
  entries.countP (fun e => e.2 = m)

@[simp] lemma countMode_map_prefix (pre : List Bool) (entries : List (List Bool × Mode))
    (m : Mode) :
    countMode (entries.map (fun e => (pre ++ e.1, e.2))) m = countMode entries m := by
  induction entries with
  | nil => simp [countMode]
  | cons e es ih => simp [countMode, List.countP_cons, Function.comp_def, ih]



@[simp] lemma filter_map_prefix (pre : List Bool) (entries : List (List Bool × Mode)) (nm : Mode) :
    (entries.map (fun e => (pre ++ e.1, e.2))).filter (fun e => e.2 = nm) =
      (entries.filter (fun e => e.2 = nm)).map (fun e => (pre ++ e.1, e.2)) := by
  induction entries with
  | nil => simp
  | cons e es ih =>
      rcases e with ⟨word, mode⟩
      cases nm <;> cases mode <;> simp [ih]

@[simp] lemma countMode_cons (e : List Bool × Mode) (es : List (List Bool × Mode)) (m : Mode) :
    countMode (e :: es) m = countMode es m + if e.2 = m then 1 else 0 := by
  simp [countMode, List.countP_cons]

@[simp] lemma countMode_stepEntries_cons (pre : List Bool) (m : Mode) (w b : ℕ)
    (es : List (List Bool × Mode)) (nm : Mode) :
    countMode (stepEntries w b ((pre, m) :: es)) nm =
      ((blockEntries w b m).filter (fun e => e.2 = nm)).length +
        countMode (stepEntries w b es) nm := by
  simp [stepEntries, countMode, List.countP_append, List.countP_map,
    List.countP_eq_length_filter]

@[simp] lemma countMode_stepEntries (w b : ℕ) (entries : List (List Bool × Mode))
    (nm : Mode) :
    countMode (stepEntries w b entries) nm =
      countMode entries free * ((blockEntries w b free).filter (fun e => e.2 = nm)).length +
      countMode entries restricted *
        ((blockEntries w b restricted).filter (fun e => e.2 = nm)).length := by
  induction entries with
  | nil => simp [countMode, stepEntries]
  | cons e es ih =>
      rcases e with ⟨pre, m⟩
      rw [countMode_stepEntries_cons, ih, countMode_cons]
      cases m <;> simp [List.countP_eq_length_filter] <;> ring

/-- Total generated words split by the two states. -/
lemma entries_length_eq_countMode (entries : List (List Bool × Mode)) :
    entries.length = countMode entries free + countMode entries restricted := by
  induction entries with
  | nil => simp [countMode]
  | cons e es ih =>
      rcases e with ⟨word, mode⟩
      calc
        ((word, mode) :: es).length = es.length + 1 := by simp
        _ = countMode es free + countMode es restricted + 1 := by rw [ih]
        _ = countMode ((word, mode) :: es) free +
            countMode ((word, mode) :: es) restricted := by
          rw [countMode_cons, countMode_cons]
          cases mode <;> simp <;> ring

/-- Rational weight vector used by the transfer matrices. -/
def blockVecQ (entries : List (List Bool × Mode)) : Fin 2 → ℚ :=
  ![countMode entries free, countMode entries restricted]

lemma blockVecQ_step_isolated (w : ℕ) (entries : List (List Bool × Mode)) (hw : 1 ≤ w) :
    blockVecQ (stepEntries w 1 entries) = blockVecQ entries ᵥ* M1Q w := by
  have hff := blockEntries_isolated_free_length w free hw
  have hfr := blockEntries_isolated_free_length w restricted hw
  have hrf := blockEntries_isolated_restricted_length w free hw
  have hrr := blockEntries_isolated_restricted_length w restricted hw
  have hw' : ((w - 1 : ℕ) : ℚ) = (w : ℚ) - 1 := by rw [Nat.cast_sub hw]; norm_num
  ext i
  fin_cases i <;>
    simp [blockVecQ, countMode_stepEntries, hff, hfr, hrf, hrr,
      midWhites_free_length w hw, midWhites_restricted_length w hw,
      M1Q, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hw'] <;> ring_nf <;> norm_num

lemma blockVecQ_step_long (w b : ℕ) (entries : List (List Bool × Mode))
    (hw : 1 ≤ w) (hb : 2 ≤ b) :
    blockVecQ (stepEntries w b entries) = blockVecQ entries ᵥ* MbQ w b := by
  have hb1 : b ≠ 1 := by omega
  have hff := blockEntries_long_free_length w b free hw hb
  have hfr := blockEntries_long_free_length w b restricted hw hb
  have hrf := blockEntries_long_restricted_length w b free hw hb
  have hrr := blockEntries_long_restricted_length w b restricted hw hb
  ext i
  fin_cases i <;>
    simp [blockVecQ, countMode_stepEntries, hff, hfr, hrf, hrr,
      selectWhites_free_length w hw, selectWhites_restricted_length w hw,
      MbQ, hb1, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring

/-- Exact matrix identity for chronological processing from arbitrary entries. -/
lemma processEntries_matrix (ps : List (ℕ × ℕ)) (entries : List (List Bool × Mode))
    (hvalid : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    blockVecQ (processEntries ps entries) = blockVecQ entries ᵥ*
      ((ps.map (fun p => MbQ p.1 p.2)).prod) := by
  induction ps generalizing entries with
  | nil => simp [processEntries]
  | cons p ps ih =>
      have hp := hvalid p (by simp)
      have hrest : ∀ q ∈ ps, 1 ≤ q.1 ∧ 1 ≤ q.2 := by
        intro q hq; exact hvalid q (by simp [hq])
      simp only [processEntries, List.map_cons, List.prod_cons]
      rw [ih _ hrest, ← Matrix.vecMul_vecMul]
      by_cases hb : p.2 = 1
      · rw [hb, blockVecQ_step_isolated p.1 entries hp.1]
        simp [MbQ]
      · have hb2 : 2 ≤ p.2 := by omega
        rw [blockVecQ_step_long p.1 p.2 entries hp.1 hb2]

/-- Exact matrix identity for the complete-block projected generator. -/
lemma nfaEntries_matrix (ps : List (ℕ × ℕ)) (m : Mode)
    (hvalid : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    blockVecQ (nfaEntries ps m) = blockVecQ [([], m)] ᵥ*
      ((ps.map (fun p => MbQ p.1 p.2)).prod) := by
  exact processEntries_matrix ps [([], m)] hvalid

/-- Final partial-tail words. -/
def tailWords (tail : Tail) (m : Mode) : List (List Bool) :=
  match tail with
  | done _ => [[]]
  | white w => RuleComparison.interiorWords RuleComparison.R30 (w - 1)
  | whiteBlack w b =>
      (selectWhites w m).map (fun white => white ++ List.replicate (b - 1) false)

/-- Vector of tail completion counts. -/
def tailVec (tail : Tail) : Fin 2 → ℚ :=
  ![(tailWords tail free).length, (tailWords tail restricted).length]

lemma tailWords_length_le (tail : Tail) (m : Mode)
    (hpos : (∀ w, tail = white w → 1 ≤ w) ∧
      ∀ w b, tail = whiteBlack w b → 1 ≤ w ∧ 1 ≤ b) :
    (tailWords tail m).length ≤ tailLength tail + 1 := by
  cases tail with
  | done last => simp [tailWords, tailLength]
  | white w =>
      have hw := hpos.1 w rfl
      simp [tailWords, tailLength,
        RuleComparison.rule30_seam_word_counts]
  | whiteBlack w b =>
      have hw := hpos.2 w b rfl
      cases m <;>
        simp [tailWords, tailLength, selectWhites_free_length w hw.1,
          selectWhites_restricted_length w hw.1] <;> omega

/-- Complete projected words, before prepending the leading black prefix. -/
def projectedEntries (Dlead : List (ℕ × ℕ)) (tail : Tail) (m : Mode) : List (List Bool) :=
  (nfaEntries Dlead m).flatMap (fun e =>
    (tailWords tail e.2).map (fun word => e.1 ++ word))

/-- Natural-number weight vectors, used before casting the final scalar. -/
def blockVecN (entries : List (List Bool × Mode)) : Fin 2 → ℕ :=
  ![countMode entries free, countMode entries restricted]

def tailVecN (tail : Tail) : Fin 2 → ℕ :=
  ![(tailWords tail free).length, (tailWords tail restricted).length]

lemma projectedEntries_length_eq_blockVecN (ps : List (ℕ × ℕ)) (tail : Tail) (m : Mode) :
    (projectedEntries ps tail m).length =
      (blockVecN (nfaEntries ps m) ⬝ᵥ tailVecN tail) := by
  simp only [projectedEntries, tailVecN, blockVecN, dotProduct, Fin.sum_univ_two]
  rw [List.length_flatMap]
  induction nfaEntries ps m with
  | nil => simp [countMode]
  | cons e es ih =>
      rcases e with ⟨word, mode⟩
      simp only [List.map_cons, List.sum_cons, List.length_map, List.length_flatMap] at ih ⊢
      rw [ih, countMode_cons, countMode_cons]
      cases mode <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] <;> ring

lemma projectedEntries_length_eq_blockVec (ps : List (ℕ × ℕ)) (tail : Tail) (m : Mode) :
    (projectedEntries ps tail m).length =
      (blockVecQ (nfaEntries ps m) ⬝ᵥ tailVec tail) := by
  have h := congrArg (fun n : ℕ => (n : ℚ))
    (projectedEntries_length_eq_blockVecN ps tail m)
  simpa [blockVecQ, tailVec, blockVecN, tailVecN, dotProduct,
    Fin.sum_univ_two, Nat.cast_add, Nat.cast_mul] using h

lemma projectedEntries_length (ps : List (ℕ × ℕ)) (tail : Tail)
    (hvalid : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    (projectedEntries ps tail free).length =
      (((ps.map (fun p => MbQ p.1 p.2)).prod) *ᵥ tailVec tail) 0 := by
  rw [projectedEntries_length_eq_blockVec, nfaEntries_matrix ps free hvalid]
  simp [blockVecQ, countMode, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

#print axioms Rule30Claim3.projectedEntries_length_eq_blockVec
#print axioms Rule30Claim3.projectedEntries_length

#print axioms Rule30Claim3.countMode_map_prefix
#print axioms Rule30Claim3.countMode_stepEntries
#print axioms Rule30Claim3.entries_length_eq_countMode
#print axioms Rule30Claim3.blockVecQ_step_isolated
#print axioms Rule30Claim3.blockVecQ_step_long
#print axioms Rule30Claim3.processEntries_matrix
#print axioms Rule30Claim3.nfaEntries_matrix
#print axioms Rule30Claim3.tailWords_length_le
#print axioms Rule30Claim3.projectedEntries_length




@[simp] lemma blockCenter_length (p : ℕ × ℕ) :
    (blockCenter p).length = p.1 + p.2 := by simp [blockCenter]

@[simp] lemma blocksCenter_length (ps : List (ℕ × ℕ)) :
    (blocksCenter ps).length = blocksLength ps := by
  simp [blocksCenter, blocksLength, List.length_flatten, List.map_map,
    Function.comp_def]

lemma tailCenter_length_pos (tail : Tail)
    (hw : ∀ w, tail = white w → 1 ≤ w)
    (hwb : ∀ w b, tail = whiteBlack w b → 1 ≤ w ∧ 1 ≤ b) :
    (tailCenter tail).length = tailLength tail + 1 := by
  cases tail with
  | done last => simp [tailCenter, tailLength]
  | white w => have h := hw w rfl; simp [tailCenter, tailLength]; omega
  | whiteBlack w b =>
      have h := hwb w b rfl
      simp [tailCenter, tailLength]
      omega

/-- Take `len` entries after `start`. -/
def chop {α : Type} (xs : List α) (start len : ℕ) : List α :=
  (xs.drop start).take len

lemma chop_append {α : Type} (pre middle rest : List α) :
    chop (pre ++ middle ++ rest) pre.length middle.length = middle := by
  induction pre with
  | nil => simp [chop]
  | cons a pre ih => simp [chop, ih]

lemma chop_map_range {α : Type} (f : ℕ → α) (N start len : ℕ) (h : start + len ≤ N) :
    chop ((List.range N).map f) start len = (List.range len).map (fun i => f (start + i)) := by
  apply List.ext_getElem
  · simp [chop, List.length_take, List.length_drop] <;> omega
  · intro i hi1 hi2
    simp [chop, List.getElem_take, List.getElem_drop, List.getElem_range,
      List.getElem_map, Nat.add_assoc]

lemma chop_first {α : Type} (pre rest : List α) :
    chop (pre ++ rest) 0 pre.length = pre := by
  simp [chop]

/-- A west trace beginning at time `t`. -/
def traceAt (x : ℕ → ℤ → Bool) (t len : ℕ) : List Bool :=
  (List.range len).map (fun i => x (t + i) (-1))

lemma traceAt_add (x : ℕ → ℤ → Bool) (t a b : ℕ) :
    traceAt x t (a + b) = traceAt x t a ++ traceAt x (t + a) b := by
  simp [traceAt, List.range_add, List.map_append, Nat.add_assoc]

lemma traceAt_head (x : ℕ → ℤ → Bool) (t w : ℕ) (hw : 0 < w) :
    (traceAt x t w).head? = some (x t (-1)) := by
  simp [traceAt, List.head?_map, List.head?_range, Nat.ne_of_gt hw]

lemma traceAt_getLast (x : ℕ → ℤ → Bool) (t w : ℕ) (hw : 0 < w) :
    (traceAt x t w).getLast?.getD false = x (t + (w - 1)) (-1) := by
  have hne : traceAt x t w ≠ [] := by
    intro h
    have hl := congrArg List.length h
    simp [traceAt] at hl
    omega
  rw [List.getLast?_eq_getLast hne]
  simp [List.getLast_eq_getElem, traceAt]

lemma actualTrace_add (x : ℕ → ℤ → Bool) (a b : ℕ) :
    actualTrace x (a + b) = actualTrace x a ++ traceAt x a b := by
  simp [actualTrace, traceAt, List.range_add, List.map_append]

lemma actualTrace_chop (x : ℕ → ℤ → Bool) (N start len : ℕ)
    (h : start + len ≤ N) :
    chop (actualTrace x N) start len = traceAt x start len := by
  exact chop_map_range (fun t => x t (-1)) N start len h

lemma center_chop (c : ℕ → Bool) (N start len : ℕ)
    (h : start + len ≤ N + 1) :
    chop (centerList c N) start len = (List.range len).map (fun i => c (start + i)) := by
  exact chop_map_range c (N + 1) start len h

#print axioms Rule30Claim3.chop_append
#print axioms Rule30Claim3.chop_map_range
#print axioms Rule30Claim3.traceAt_add
#print axioms Rule30Claim3.traceAt_head
#print axioms Rule30Claim3.traceAt_getLast
#print axioms Rule30Claim3.actualTrace_add
#print axioms Rule30Claim3.actualTrace_chop
#print axioms Rule30Claim3.center_chop


/-- The terminal-zero tail after the first mid candidate. -/
def restWhites (w : ℕ) : List (List Bool) :=
  (List.range (w - 1)).map (fun j => midWhite w (j + 1))

@[simp] lemma baseWhite_cons_false (w : ℕ) (hw : 1 ≤ w) :
    false :: baseWhite w = baseWhite (w + 1) := by
  rw [show w = (w - 1) + 1 by omega]
  simp [baseWhite, List.replicate_succ]

@[simp] lemma midWhite_cons_false (w j : ℕ) (hj : j ≤ w - 1) :
    false :: midWhite w j = midWhite (w + 1) (j + 1) := by
  simp [midWhite, List.replicate_succ]
  omega

@[simp] lemma canonical_eq_midWhite (w : ℕ) :
    Rule30WhiteRun.canonical w = midWhite (w + 1) 0 := by
  simp [Rule30WhiteRun.canonical, midWhite]

@[simp] lemma restWhites_map_false (w : ℕ) (hw : 1 ≤ w) :
    (midWhites w free).map (List.cons false) = restWhites (w + 1) := by
  apply List.ext_getElem
  · simp [restWhites, midWhites] <;> omega
  · intro i hi1 hi2
    simp [restWhites, midWhites, List.getElem_cons, List.getElem_map,
      List.getElem_range, midWhite_cons_false]
    simp [restWhites, midWhites] at hi1 hi2
    split_ifs with h
    · subst i
      simp
    · have hi : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)
      rw [hi, midWhite_cons_false w i (by omega)]


@[simp] lemma selectWhites_map_false (w : ℕ) (hw : 1 ≤ w) :
    (selectWhites w free).map (List.cons false) =
      baseWhite (w + 1) :: restWhites (w + 1) := by
  rw [selectWhites, List.map_cons, baseWhite_cons_false w hw,
    restWhites_map_false w hw]

/-- The explicit generators are exactly the ratchet candidates, up to order. -/
lemma candidates_perm (w : ℕ) (hw : 1 ≤ w) :
    List.Perm (Rule30WhiteRun.candidates w) (selectWhites w free) := by
  induction w with
  | zero => omega
  | succ w ih =>
      cases w with
      | zero =>
          simpa [selectWhites, midWhites, baseWhite, midWhite,
        Rule30WhiteRun.candidates] using (List.Perm.swap ([true] : List Bool) ([false] : List Bool) [])
      | succ w =>
          have hi := ih (by omega)
          rw [show w + 1 + 1 = (w + 1) + 1 from rfl,
            Rule30WhiteRun.candidates.eq_def]
          dsimp only [Nat.add] at *
          have hn : w + 1 ≠ 0 := by omega
          simp only [hn, ↓reduceIte] at *
          have hp := (hi.map (List.cons false)).append_right [Rule30WhiteRun.canonical (w + 1)]
          have htail := restWhites_map_false (w + 1) (by omega)
          have hbase := baseWhite_cons_false (w + 1) (by omega)
          have hcan := canonical_eq_midWhite (w + 1)
          have hs : selectWhites (w + 2) free =
              baseWhite (w + 2) :: midWhite (w + 2) 0 :: restWhites (w + 2) := by
            rfl
          rw [hs] at *
          rw [selectWhites_map_false (w + 1) (by omega), hcan] at hp
          have hswap : (baseWhite (w + 2) ::
              (restWhites (w + 2) ++ [midWhite (w + 2) 0])).Perm
            (baseWhite (w + 2) :: midWhite (w + 2) 0 :: restWhites (w + 2)) :=
            List.Perm.cons _ (List.perm_append_singleton _ _)
          exact hp.trans hswap

lemma mem_selectWhites_of_mem_candidates {w : ℕ} (hw : 1 ≤ w)
    {white : List Bool} (h : white ∈ Rule30WhiteRun.candidates w) :
    white ∈ selectWhites w free :=
  (candidates_perm w hw).mem_iff.mp h

#print axioms Rule30Claim3.baseWhite_cons_false
#print axioms Rule30Claim3.midWhite_cons_false
#print axioms Rule30Claim3.canonical_eq_midWhite
#print axioms Rule30Claim3.restWhites_map_false
#print axioms Rule30Claim3.candidates_perm
#print axioms Rule30Claim3.mem_selectWhites_of_mem_candidates


@[simp] lemma baseWhite_head (w : ℕ) (hw : 1 ≤ w) :
    (baseWhite w).head? = some (if w = 1 then true else false) := by
  by_cases h : w = 1
  · simp_all [baseWhite, List.head?_replicate, List.head?_append]
  · have hw0 : w - 1 ≠ 0 := by omega
    simp [baseWhite, List.head?_replicate, List.head?_append, hw0]
    exact h

@[simp] lemma midWhite_head (w j : ℕ) (hj : j ≤ w - 1) :
    (midWhite w j).head? = some (if j = 0 ∧ 1 < w then true else false) := by
  by_cases hj0 : j = 0
  · subst j
    by_cases hlt : 1 < w
    · have hw0 : w - 1 ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hlt
      simp [midWhite, List.head?_replicate, List.head?_append, hlt, hw0]
    · interval_cases w <;> decide
  · by_cases hw1 : w = 1
    · simp [midWhite, List.head?_replicate, List.head?_append, hw1, hj0]
    · have hwlt : 1 < w := by omega
      simp [midWhite, List.head?_replicate, List.head?_append, hwlt, hj0]

@[simp] lemma baseWhite_last (w : ℕ) (hw : 1 ≤ w) :
    (baseWhite w).getLast?.getD false = true := by
  simp [baseWhite, List.getLast?_replicate]

@[simp] lemma midWhite_last (w j : ℕ) (hj : j ≤ w - 1) :
    (midWhite w j).getLast?.getD false = false := by
  simp [midWhite]

lemma mem_midWhites_last {w : ℕ} (hw : 0 < w) {m : Mode} {white : List Bool}
    (h : white ∈ midWhites w m) : white.getLast?.getD false = false := by
  cases m with
  | free =>
      simp only [midWhites, List.mem_cons, List.mem_map] at h
      rcases h with h | ⟨j, hj, hjw⟩
      · subst white
        exact midWhite_last w 0 (by omega)
      · subst white
        apply midWhite_last
        have hj' := List.mem_range.mp hj
        omega
  | restricted =>
      by_cases hw1 : w = 1
      · simp [midWhites, hw1] at h
      · simp only [midWhites, if_neg hw1, List.mem_map] at h
        rcases h with ⟨j, hj, hjw⟩
        subst white
        apply midWhite_last
        have hj' := List.mem_range.mp hj
        omega

lemma mem_selectWhites_restricted_of_head (w : ℕ) (hw : 1 ≤ w)
    {white : List Bool} (hmem : white ∈ selectWhites w free)
    (hhead : white.head? = some (if w = 1 then true else false)) :
    white ∈ selectWhites w restricted := by
  cases w with
  | zero => omega
  | succ w =>
      cases w with
      | zero =>
          simp [selectWhites, midWhites] at hmem ⊢
          rcases hmem with h | h
          · exact h
          · have hh := midWhite_head 1 0 (by decide)
            rw [h] at hhead
            cases hhead
      | succ w =>
          simp [selectWhites, midWhites] at hmem ⊢
          rcases hmem with h | h | h
          · exact Or.inl h
          · exfalso
            subst white
            have hh := midWhite_head (w + 2) 0 (by omega)
            rw [hh] at hhead
            cases hhead
          · exact Or.inr h

lemma westWord_eq_traceAt (x : ℕ → ℤ → Bool) (t w : ℕ) :
    Rule30WhiteRun.westWord (fun s => x s (-1)) t w = traceAt x t w := by
  induction w generalizing t with
  | zero => simp [Rule30WhiteRun.westWord, traceAt]
  | succ w ih =>
      apply List.ext_getElem
      · simp [traceAt, Rule30WhiteRun.westWord_length]
      · intro i hi1 hi2
        cases i with
        | zero => simp [Rule30WhiteRun.westWord, traceAt]
        | succ i =>
            simp [Rule30WhiteRun.westWord, traceAt, List.getElem_cons_succ,
              List.getElem_range, List.getElem_map, ih]
            rw [show t + 1 + i = t + (i + 1) by omega]

#print axioms Rule30Claim3.baseWhite_head
#print axioms Rule30Claim3.midWhite_head
#print axioms Rule30Claim3.baseWhite_last
#print axioms Rule30Claim3.midWhite_last
#print axioms Rule30Claim3.mem_midWhites_last
#print axioms Rule30Claim3.mem_selectWhites_restricted_of_head
#print axioms Rule30Claim3.westWord_eq_traceAt


/-- Deterministic west prefix contributed by a leading black run. -/
def leadWord (c : ℕ → Bool) (lead : ℕ) : List Bool :=
  (List.range lead).map (fun t => !c (t + 1))

/-- The explicit projected finite set of length-`N` west prefixes. -/
noncomputable def ProjectedW1Prefixes (c : ℕ → Bool) (N : ℕ) : Finset (List Bool) :=
  let D := centerToBlocks c N
  ((projectedEntries D.blocks D.tail free).map (fun word => leadWord c D.lead ++ word)).toFinset

/-- Actual Rule 30 space-time orbits on the bi-infinite spatial lattice. -/
def IsRule30Orbit (x : ℕ → ℤ → Bool) : Prop :=
  ∀ t i, x (t + 1) i = RuleComparison.rule30 (x t (i - 1)) (x t i) (x t (i + 1))

/-- Black center cells force the nearest west bit directly from the next center. -/
lemma black_W1 (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (t : ℕ) (hblack : c t = true) : x t (-1) = !c (t + 1) := by
  have h := horb t 0
  rw [hc t, hc (t + 1), hblack] at h
  cases hw : x t (-1) <;> cases he : x t 1 <;>
    simp_all [RuleComparison.rule30]

/-- White center cells give `W1 = E1 XOR c(next)`. -/
lemma white_W1 (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (t : ℕ) (hwhite : c t = false) :
    x t (-1) = Bool.xor (x t 1) (c (t + 1)) := by
  have h := horb t 0
  rw [hc t, hc (t + 1), hwhite] at h
  cases hw : x t (-1) <;> cases he : x t 1 <;>
    simp_all [RuleComparison.rule30]

lemma orbit_center_seam (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t) :
    Rule30WhiteRun.CenterSeam c (fun t => x t (-1)) (fun t => x t 1) := by
  intro t
  have h := horb t 0
  rw [hc t, hc (t + 1)] at h
  simpa [RuleComparison.rule30] using h

lemma orbit_east_seam (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t) :
    Rule30WhiteRun.EastSeam c (fun t => x t 1) (fun t => x t 2) := by
  intro t
  have h := horb t 1
  norm_num at h
  rw [hc t] at h
  simpa [RuleComparison.rule30] using h

/-- Invariant attached to a projected state at a white-run start. -/
def ModeInv (x : ℕ → ℤ → Bool) (t : ℕ) (m : Mode) : Prop :=
  m = restricted → x t 1 = false

lemma modeInv_free (x : ℕ → ℤ → Bool) (t : ℕ) : ModeInv x t free := by
  intro h
  cases h

#print axioms Rule30Claim3.blockCenter_length
#print axioms Rule30Claim3.blocksCenter_length
#print axioms Rule30Claim3.tailCenter_length_pos
#print axioms Rule30Claim3.chop_first
#print axioms Rule30Claim3.black_W1
#print axioms Rule30Claim3.white_W1
#print axioms Rule30Claim3.orbit_center_seam
#print axioms Rule30Claim3.orbit_east_seam
#print axioms Rule30Claim3.modeInv_free

/-- West prefixes realized by an actual orbit with prescribed center `c`. -/
noncomputable def actualW1Prefixes (c : ℕ → Bool) (N : ℕ) : Finset (List Bool) := by
  classical
  exact (ProjectedW1Prefixes c N).filter (fun word : List Bool =>
    word.length = N ∧ ∃ x : ℕ → ℤ → Bool, IsRule30Orbit x ∧
      (∀ t, x t 0 = c t) ∧ actualTrace x N = word)

lemma block_white_mem (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (t w : ℕ) (m : Mode) (hw : 0 < w)
    (hwhite : ∀ i < w, c (t + i) = false) (hblack : c (t + w) = true)
    (hM : ModeInv x t m) :
    traceAt x t w ∈ selectWhites w m := by
  have hC := orbit_center_seam c x horb hc
  have hE := orbit_east_seam c x horb hc
  have hcand := Rule30WhiteRun.westWord_mem_candidateSet hC hE hwhite hblack hw
  have hcand' := Rule30WhiteRun.mem_candidateSet.mp hcand
  have hfree := mem_selectWhites_of_mem_candidates hw
    (Rule30WhiteRun.mem_candidates_complete hcand'.1 hcand'.2)
  have hfree' : traceAt x t w ∈ selectWhites w free := by
    simpa only [westWord_eq_traceAt] using hfree
  cases m with
  | free => exact hfree'
  | restricted =>
      apply mem_selectWhites_restricted_of_head w hw hfree'
      have hwbit : x t (-1) = c (t + 1) := by
        simpa [hM rfl] using white_W1 c x horb hc t (hwhite 0 hw)
      have hnext : c (t + 1) = (if w = 1 then true else false) := by
        by_cases hw1 : w = 1
        · subst w
          simpa using hblack
        · have h1 : 1 < w := by omega
          simpa [hw1] using hwhite 1 h1
      rw [traceAt_head x t w hw, hwbit, hnext]

lemma blackSuffix_eq_traceAt (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (t w b : ℕ) (hb : 0 < b)
    (hblack : ∀ i < b, c (t + w + i) = true)
    (hafter : c (t + w + b) = false) :
    traceAt x (t + w) b = blackSuffix b := by
  apply List.ext_getElem
  · simp [traceAt, blackSuffix, Nat.sub_add_cancel hb]
  · intro i hi1 hi2
    have hi1' : i < b := by simpa [traceAt] using hi1
    have h := black_W1 c x horb hc (t + w + i) (hblack i hi1')
    by_cases hi : i < b - 1
    · have hnext : c (t + w + i + 1) = true := hblack (i + 1) (by omega)
      simp [traceAt, blackSuffix, List.getElem_range, List.getElem_map,
        List.getElem_replicate, hi, h, hnext]
    · have hieq : i = b - 1 := by omega
      have hindex : t + w + (b - 1) + 1 = t + w + b := by omega
      rw [hieq, hindex, hafter] at h
      simp [traceAt, blackSuffix, List.getElem_range, List.getElem_map,
        List.getElem_replicate, hieq, h]

lemma actual_block_mem (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (t w b : ℕ) (m : Mode) (hw : 0 < w) (hb : 0 < b)
    (hwhite : ∀ i < w, c (t + i) = false)
    (hblack : ∀ i < b, c (t + w + i) = true)
    (hafter : c (t + w + b) = false)
    (hM : ModeInv x t m) :
    ∃ cell ∈ blockEntries w b m,
      cell.1 = traceAt x t (w + b) ∧ ModeInv x (t + w + b) cell.2 := by
  have hwmem := block_white_mem c x horb hc t w m hw hwhite (hblack 0 hb) hM
  have hbs := blackSuffix_eq_traceAt c x horb hc t w b hb hblack hafter
  have htr := traceAt_add x t w b
  by_cases hb1 : b = 1
  · subst b
    rcases List.mem_cons.mp hwmem with hbase | hmid
    · refine ⟨(baseWhite w ++ blackSuffix 1, free), ?_, ?_, modeInv_free _ _⟩
      · simp only [blockEntries, if_pos rfl]
        exact List.mem_cons.mpr (Or.inl rfl)
      · change baseWhite w ++ blackSuffix 1 = traceAt x t (w + 1)
        rw [htr, hbs, hbase]
    · refine ⟨(traceAt x t w ++ blackSuffix 1, restricted), ?_, ?_, ?_⟩
      · simp only [blockEntries, if_pos rfl]
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨traceAt x t w, hmid, rfl⟩
      · change traceAt x t w ++ blackSuffix 1 = traceAt x t (w + 1)
        rw [htr, hbs]
      · intro _
        have hlast : x (t + (w - 1)) (-1) = false := by
          have h := mem_midWhites_last hw hmid
          rwa [traceAt_getLast x t w hw] at h
        have hs1 : t + (w - 1) + 1 = t + w := by omega
        have hs2 : t + (w - 1) + 2 = t + w + 1 := by omega
        have hclaim := Rule30Audit.claim2_seam c (fun s => x s (-1)) (fun s => x s 1)
          (fun s => x s 2) (orbit_center_seam c x horb hc)
          (orbit_east_seam c x horb hc) (t + (w - 1))
          (by simpa using hwhite (w - 1) (by omega))
          (by rw [hs1]; simpa using hblack 0 hb)
          (by rw [hs2]; exact hafter)
          (by simpa using hlast)
        have he := hclaim.2.2.1
        rw [hs2] at he
        exact he
  · have hb2 : 2 ≤ b := by omega
    refine ⟨(traceAt x t w ++ blackSuffix b, free), ?_, ?_, modeInv_free _ _⟩
    · simp only [blockEntries, if_neg hb1]
      exact List.mem_map.mpr ⟨traceAt x t w, hwmem, rfl⟩
    · change traceAt x t w ++ blackSuffix b = traceAt x t (w + b)
      rw [htr, hbs]

#print axioms Rule30Claim3.block_white_mem
#print axioms Rule30Claim3.blackSuffix_eq_traceAt
#print axioms Rule30Claim3.actual_block_mem

lemma projected_card_le_length (c : ℕ → Bool) (N : ℕ) :
    (ProjectedW1Prefixes c N).card ≤ (projectedEntries (centerToBlocks c N).blocks
      (centerToBlocks c N).tail free).length := by
  classical
  let D := centerToBlocks c N
  change (((projectedEntries D.blocks D.tail free).map
    (fun word => leadWord c D.lead ++ word)).toFinset).card ≤
      (projectedEntries D.blocks D.tail free).length
  let words : List (List Bool) := (projectedEntries D.blocks D.tail free).map
    (fun word => leadWord c D.lead ++ word)
  have h := List.toFinset_card_le words
  simpa only [List.length_map, words] using h

/-- Cardinality of the complete projected set, with the same constant as the
backward suffix matrix bound. -/
theorem projected_W1_prefix_card_bound (c : ℕ → Bool) (N : ℕ) :
    ((ProjectedW1Prefixes c N).card : ℚ) ≤ (100 / 37 : ℚ) * rQ ^ N := by
  let D := centerToBlocks c N
  have hD : D = centerToBlocks c N := rfl
  have htail : ∀ i : Fin 2, tailVec D.tail i ≤ (tailLength D.tail : ℚ) + 1 := by
    intro i
    fin_cases i
    · change ((tailWords D.tail free).length : ℚ) ≤ (tailLength D.tail : ℚ) + 1
      exact_mod_cast tailWords_length_le D.tail free ⟨D.white_pos, D.whiteBlack_pos⟩
    · change ((tailWords D.tail restricted).length : ℚ) ≤ (tailLength D.tail : ℚ) + 1
      exact_mod_cast tailWords_length_le D.tail restricted ⟨D.white_pos, D.whiteBlack_pos⟩
  have hbound := uniform_block_tail_bound D.blocks (tailLength D.tail)
    (tailVec D.tail) D.blocks_valid htail
  have hlen := projectedEntries_length D.blocks D.tail D.blocks_valid
  have hcard := projected_card_le_length c N
  rw [← hD] at hcard
  have hcardQ0 : ((ProjectedW1Prefixes c N).card : ℚ) ≤
      (projectedEntries D.blocks D.tail free).length := by exact_mod_cast hcard
  have hcardQ : ((ProjectedW1Prefixes c N).card : ℚ) ≤
      (((D.blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ tailVec D.tail) 0 :=
    le_trans hcardQ0 (le_of_eq hlen)
  have hsum : ((D.blocks.map (fun p => p.1 + p.2)).sum) = blocksLength D.blocks := by
    rfl
  have htotal : blocksLength D.blocks + tailLength D.tail + D.lead = N := by
    have h := D.total
    omega
  rw [hsum] at hbound
  have hbound' : (((D.blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
      tailVec D.tail) 0 ≤ (100 / 37 : ℚ) * rQ ^ N := by
    have hNle : blocksLength D.blocks + tailLength D.tail ≤ N := by omega
    have hpow := pow_le_pow_right₀ (a := rQ) (by norm_num [rQ]) hNle
    exact le_trans hbound (mul_le_mul_of_nonneg_left hpow (by norm_num))
  exact le_trans hcardQ hbound'

/-- The tightened matrix is definitionally the same block matrix. -/
lemma tight_MbQ_eq (w b : ℕ) : TightBound.MbQ w b = MbQ w b := rfl

theorem projected_W1_prefix_card_bound_tight (c : ℕ → Bool) (N : ℕ) :
    ((ProjectedW1Prefixes c N).card : ℚ) ≤ (100 / 37 : ℚ) * TightBound.rTightQ ^ N := by
  let D := centerToBlocks c N
  have hD : D = centerToBlocks c N := rfl
  have htail : ∀ i : Fin 2, tailVec D.tail i ≤ (tailLength D.tail : ℚ) + 1 := by
    intro i
    fin_cases i
    · change ((tailWords D.tail free).length : ℚ) ≤ (tailLength D.tail : ℚ) + 1
      exact_mod_cast tailWords_length_le D.tail free ⟨D.white_pos, D.whiteBlack_pos⟩
    · change ((tailWords D.tail restricted).length : ℚ) ≤ (tailLength D.tail : ℚ) + 1
      exact_mod_cast tailWords_length_le D.tail restricted ⟨D.white_pos, D.whiteBlack_pos⟩
  have hbound := TightBound.uniform_block_tail_bound_tight D.blocks (tailLength D.tail)
    (tailVec D.tail) D.blocks_valid htail
  simp only [tight_MbQ_eq] at hbound
  have hlen := projectedEntries_length D.blocks D.tail D.blocks_valid
  have hcard := projected_card_le_length c N
  rw [← hD] at hcard
  have hcardQ0 : ((ProjectedW1Prefixes c N).card : ℚ) ≤
      (projectedEntries D.blocks D.tail free).length := by exact_mod_cast hcard
  have hcardQ : ((ProjectedW1Prefixes c N).card : ℚ) ≤
      (((D.blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ tailVec D.tail) 0 :=
    le_trans hcardQ0 (le_of_eq hlen)
  have hsum : ((D.blocks.map (fun p => p.1 + p.2)).sum) = blocksLength D.blocks := by
    rfl
  have htotal : blocksLength D.blocks + tailLength D.tail + D.lead = N := by
    have h := D.total
    omega
  rw [hsum] at hbound
  have hbound' : (((D.blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
      tailVec D.tail) 0 ≤ (100 / 37 : ℚ) * TightBound.rTightQ ^ N := by
    have hNle : blocksLength D.blocks + tailLength D.tail ≤ N := by omega
    have hpow := pow_le_pow_right₀ (a := TightBound.rTightQ) (by norm_num [TightBound.rTightQ]) hNle
    exact le_trans hbound (mul_le_mul_of_nonneg_left hpow (by norm_num))
  exact le_trans hcardQ hbound'



/-- The center word observed from time `t`, with one bit per list entry. -/
def CenterWord (c : ℕ → Bool) (t : ℕ) (xs : List Bool) : Prop :=
  (List.range xs.length).map (fun i => c (t + i)) = xs

lemma centerWord_bit {c : ℕ → Bool} {t : ℕ} {xs : List Bool}
    (h : CenterWord c t xs) {i : ℕ} (hi : i < xs.length) : c (t + i) = xs[i] := by
  have hget := congrArg (fun ys : List Bool => ys[i]?) h
  rw [List.getElem?_map, List.getElem?_range (by simpa using hi),
    List.getElem?_eq_getElem hi] at hget
  exact Option.some.inj hget

lemma centerWord_append_left {c : ℕ → Bool} {t : ℕ} {xs ys : List Bool}
    (h : CenterWord c t (xs ++ ys)) : CenterWord c t xs := by
  apply List.ext_getElem
  · simp [CenterWord]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hb := centerWord_bit h (i := i) (by simp; omega)
    rw [List.getElem_append_left hi2] at hb
    exact hb

lemma centerWord_append_right {c : ℕ → Bool} {t : ℕ} {xs ys : List Bool}
    (h : CenterWord c t (xs ++ ys)) : CenterWord c (t + xs.length) ys := by
  apply List.ext_getElem
  · simp [CenterWord]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hb := centerWord_bit h (i := xs.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at hb
    simpa [Nat.add_assoc] using hb

lemma centerWord_head {c : ℕ → Bool} {t : ℕ} {xs : List Bool}
    (h : CenterWord c t xs) (hne : xs ≠ []) : xs.head? = some (c t) := by
  have hh := congrArg List.head? h
  have hlen : xs.length ≠ 0 := by simpa using hne
  simp [List.head?_map, List.head?_range, hlen] at hh
  exact hh.symm

/-- Center conditions on one complete white/black block, including the white
bit immediately after it. -/
def BlockAt (c : ℕ → Bool) (t : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧
    (∀ i < p.1, c (t + i) = false) ∧
    (∀ i < p.2, c (t + p.1 + i) = true) ∧
    c (t + p.1 + p.2) = false

/-- Center conditions on a chronological list of complete blocks. -/
def BlocksAt (c : ℕ → Bool) (t : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: ps => BlockAt c t p ∧ BlocksAt c (t + p.1 + p.2) ps

lemma blocksTail_head_false (ps : List (ℕ × ℕ)) (tail : Tail)
    (hvalid : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hdone : tail ≠ done true)
    (hw : ∀ w, tail = white w → 1 ≤ w)
    (hwb : ∀ w b, tail = whiteBlack w b → 1 ≤ w ∧ 1 ≤ b) :
    (blocksCenter ps ++ tailCenter tail).head? = some false := by
  cases ps with
  | nil =>
      cases tail with
      | done last =>
          cases last with
          | false => simp [blocksCenter, tailCenter]
          | true => exact (hdone rfl).elim
      | white w =>
          have h := hw w rfl
          simp [blocksCenter, tailCenter, List.head?_replicate, Nat.ne_of_gt h]
      | whiteBlack w b =>
          have h := (hwb w b rfl).1
          simp [blocksCenter, tailCenter, List.head?_append, List.head?_replicate, Nat.ne_of_gt h]
  | cons p ps =>
      have hp := hvalid p (by simp)
      rcases p with ⟨w, b⟩
      simp [blocksCenter, blockCenter, List.head?_append, List.head?_replicate,
        Nat.ne_of_gt hp.1]

lemma blocksAt_of_centerWord (c : ℕ → Bool) (t : ℕ) (ps : List (ℕ × ℕ)) (tail : Tail)
    (hvalid : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hdone : tail = done true → ps = [])
    (hw : ∀ w, tail = white w → 1 ≤ w)
    (hwb : ∀ w b, tail = whiteBlack w b → 1 ≤ w ∧ 1 ≤ b)
    (h : CenterWord c t (blocksCenter ps ++ tailCenter tail)) : BlocksAt c t ps := by
  by_cases hdt : tail = done true
  · have hnil := hdone hdt
    subst ps
    trivial
  · induction ps generalizing t with
    | nil => trivial
    | cons p ps ih =>
        have hp := hvalid p (by simp)
        have hrest : ∀ q ∈ ps, 1 ≤ q.1 ∧ 1 ≤ q.2 := by
          intro q hq
          exact hvalid q (by simp [hq])
        have hform : blocksCenter (p :: ps) ++ tailCenter tail =
            blockCenter p ++ (blocksCenter ps ++ tailCenter tail) := by
          simp [blocksCenter, List.append_assoc]
        rw [hform] at h
        have hpword := centerWord_append_left h
        have hrestword := centerWord_append_right h
        have hhead := blocksTail_head_false ps tail hrest hdt hw hwb
        have hrestne : blocksCenter ps ++ tailCenter tail ≠ [] := by
          intro hn
          rw [hn] at hhead
          contradiction
        have hh := centerWord_head hrestword hrestne
        rw [hhead] at hh
        have hafter : c (t + (p.1 + p.2)) = false := by
          simpa [blockCenter_length] using (Option.some.inj hh).symm
        refine ⟨?_, ?_⟩
        · refine ⟨by omega, by omega, ?_, ?_, ?_⟩
          · change CenterWord c t (List.replicate p.1 false ++ List.replicate p.2 true) at hpword
            have hleft := centerWord_append_left hpword
            intro i hi
            simpa [List.getElem_replicate, hi] using centerWord_bit hleft (i := i) (by simpa using hi)
          · change CenterWord c t (List.replicate p.1 false ++ List.replicate p.2 true) at hpword
            have hright := centerWord_append_right hpword
            intro i hi
            simpa [List.getElem_replicate, hi] using centerWord_bit hright (i := i) (by simpa using hi)
          · simpa [Nat.add_assoc] using hafter
        · apply ih (t + p.1 + p.2) hrest (fun h => (hdt h).elim)
          simpa [blockCenter_length, Nat.add_assoc] using hrestword


/-- All cells in a leading black run. -/
def LeadAt (c : ℕ → Bool) (lead : ℕ) : Prop := ∀ i < lead, c i = true

lemma leadAt_of_centerWord {c : ℕ → Bool} {lead : ℕ}
    (h : CenterWord c 0 (List.replicate lead true)) : LeadAt c lead := by
  have hleft := h
  intro i hi
  have hb := centerWord_bit hleft (i := i) (by simpa using hi)
  simpa [List.getElem_replicate, hi] using hb

lemma actualTrace_lead (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (lead : ℕ) (hlead : LeadAt c lead) : actualTrace x lead = leadWord c lead := by
  apply List.ext_getElem
  · simp [actualTrace, leadWord]
  · intro i hi1 hi2
    have hi : i < lead := by simpa [leadWord] using hi2
    have h := black_W1 c x horb hc i (hlead i hi)
    simp [actualTrace, leadWord, List.getElem_range, List.getElem_map, h]

/-- A realized entry remains realized after any chronological list of complete
blocks.  The parameter `done` is the length of its already realized prefix. -/
lemma actual_processEntries_mem (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (ps : List (ℕ × ℕ)) (entries : List (List Bool × Mode))
    (start done : ℕ) (e : List Bool × Mode)
    (hAt : BlocksAt c (start + done) ps)
    (he : e ∈ entries) (heword : e.1 = traceAt x start done)
    (hM : ModeInv x (start + done) e.2) :
    ∃ e' ∈ processEntries ps entries,
      e'.1 = traceAt x start (done + blocksLength ps) ∧
      ModeInv x (start + done + blocksLength ps) e'.2 := by
  induction ps generalizing entries done e with
  | nil =>
      exact ⟨e, he, by simpa [blocksLength] using heword,
        by simpa [blocksLength] using hM⟩
  | cons p ps ih =>
      rcases hAt with ⟨hp, hrest⟩
      rcases hp with ⟨hw, hb, hwhite, hblack, hafter⟩
      rcases actual_block_mem c x horb hc (start + done) p.1 p.2 e.2 hw hb
        hwhite hblack hafter hM with ⟨cell, hcellmem, hcelleq, hcellM⟩
      let e1 : List Bool × Mode := (e.1 ++ cell.1, cell.2)
      have he1mem : e1 ∈ stepEntries p.1 p.2 entries := by
        apply List.mem_flatMap.mpr
        refine ⟨e, he, ?_⟩
        exact List.mem_map.mpr ⟨cell, hcellmem, rfl⟩
      have he1word : e1.1 = traceAt x start (done + (p.1 + p.2)) := by
        dsimp [e1]
        rw [heword, hcelleq]
        exact (traceAt_add x start done (p.1 + p.2)).symm
      have hM1 : ModeInv x (start + (done + (p.1 + p.2))) e1.2 := by
        simpa [e1, Nat.add_assoc] using hcellM
      have hrec := ih (entries := stepEntries p.1 p.2 entries)
        (done := done + (p.1 + p.2)) (e := e1) (by simpa [Nat.add_assoc] using hrest) he1mem he1word hM1
      simpa [processEntries, blocksLength, Nat.add_assoc] using hrec

lemma actual_nfaEntries_mem (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (ps : List (ℕ × ℕ)) (start : ℕ) (hAt : BlocksAt c start ps) :
    ∃ e ∈ nfaEntries ps free,
      e.1 = traceAt x start (blocksLength ps) ∧
      ModeInv x (start + blocksLength ps) e.2 := by
  have h := actual_processEntries_mem c x horb hc ps [([], free)] start 0 ([], free)
    (by simpa using hAt) (by simp) (by simp [traceAt]) (by simpa using modeInv_free x start)
  simpa [nfaEntries] using h

/-- Chain relation on a regularly sampled Boolean word. -/
lemma chainFrom_traceAt (R : Bool → Bool → Bool) (previous : Bool)
    (f : ℕ → Bool) (t n : ℕ)
    (hhead : 0 < n → R previous (f t) = true)
    (hstep : ∀ i, i + 1 < n → R (f (t + i)) (f (t + i + 1)) = true) :
    RuleComparison.ChainFrom R previous ((List.range n).map (fun i => f (t + i))) := by
  induction n generalizing previous t with
  | zero => simp [RuleComparison.ChainFrom]
  | succ n ih =>
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, RuleComparison.ChainFrom]
      refine ⟨hhead (by omega), ?_⟩
      have htail := ih (previous := f t) (t := t + 1)
        (fun hn => by simpa using hstep 0 (by omega))
        (fun i hi => by
          have hs := hstep (i + 1) (by omega)
          have he1 : t + 1 + i = t + (i + 1) := by omega
          rwa [he1])
      have hf : (fun i => f (t + (i + 1))) = (fun i => f (t + 1 + i)) := by
        funext i
        have he : t + (i + 1) = t + 1 + i := by omega
        rw [he]
      simpa only [List.map_map, Function.comp_def, Nat.succ_eq_add_one, Nat.add_zero, hf] using htail

/-- A realized final partial segment belongs to the projected tail list. -/
lemma actual_tail_mem (c : ℕ → Bool) (x : ℕ → ℤ → Bool)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t)
    (tail : Tail) (t : ℕ) (m : Mode)
    (hw : ∀ w, tail = white w → 1 ≤ w)
    (hwb : ∀ w b, tail = whiteBlack w b → 1 ≤ w ∧ 1 ≤ b)
    (hcenter : CenterWord c t (tailCenter tail)) (hM : ModeInv x t m) :
    ∃ word ∈ tailWords tail m, word = traceAt x t (tailLength tail) := by
  cases tail with
  | done last =>
      exact ⟨[], by simp [tailWords], by simp [tailLength, traceAt]⟩
  | white w =>
      have hwpos := hw w rfl
      change CenterWord c t (List.replicate w false) at hcenter
      have hwhite : ∀ i < w, c (t + i) = false := by
        intro i hi
        simpa [List.getElem_replicate, hi] using
          centerWord_bit hcenter (i := i) (by simpa using hi)
      have hchain : RuleComparison.ChainFrom RuleComparison.R30 false (traceAt x t (w - 1)) := by
        unfold traceAt
        apply chainFrom_traceAt (f := fun s => x s (-1)) (t := t) (n := w - 1)
        · intro _
          simp [RuleComparison.R30]
        · intro i hi
          have hle := Rule30WhiteRun.west_step
            (orbit_center_seam c x horb hc) (orbit_east_seam c x horb hc)
            hwhite (w := w) (k := i) (by omega)
          cases h0 : x (t + i) (-1) <;> cases h1 : x (t + i + 1) (-1) <;>
            simp_all [RuleComparison.R30]
          exact (by decide : ¬ ((true : Bool) ≤ false)) hle
      refine ⟨traceAt x t (w - 1), ?_, by simp [tailLength]⟩
      change traceAt x t (w - 1) ∈ RuleComparison.pathsFrom RuleComparison.R30 false (w - 1)
      rw [RuleComparison.mem_pathsFrom]
      exact ⟨by simp [traceAt], hchain⟩
  | whiteBlack w b =>
      have hpos := hwb w b rfl
      change CenterWord c t (List.replicate w false ++ List.replicate b true) at hcenter
      have hleft := centerWord_append_left hcenter
      have hright := centerWord_append_right hcenter
      have hwhite : ∀ i < w, c (t + i) = false := by
        intro i hi
        simpa [List.getElem_replicate, hi] using
          centerWord_bit hleft (i := i) (by simpa using hi)
      have hblack : ∀ i < b, c (t + w + i) = true := by
        intro i hi
        simpa [List.getElem_replicate, hi] using
          centerWord_bit hright (i := i) (by simpa using hi)
      have hwmem := block_white_mem c x horb hc t w m hpos.1 hwhite (hblack 0 hpos.2) hM
      have hbpre : traceAt x (t + w) (b - 1) = List.replicate (b - 1) false := by
        apply List.ext_getElem
        · simp [traceAt]
        · intro i hi1 hi2
          have hi : i < b - 1 := by simpa [traceAt] using hi1
          have hbit := black_W1 c x horb hc (t + w + i) (hblack i (by omega))
          have hnext : c (t + w + i + 1) = true := hblack (i + 1) (by omega)
          simp [traceAt, List.getElem_range, List.getElem_map,
            List.getElem_replicate, hbit, hnext, hi]
      refine ⟨traceAt x t w ++ List.replicate (b - 1) false, ?_, ?_⟩
      · change (traceAt x t w ++ List.replicate (b - 1) false) ∈
          (selectWhites w m).map (fun white => white ++ List.replicate (b - 1) false)
        exact List.mem_map.mpr ⟨traceAt x t w, hwmem, rfl⟩
      · change traceAt x t w ++ List.replicate (b - 1) false =
          traceAt x t (w + b - 1)
        have hsum : w + b - 1 = w + (b - 1) := by omega
        rw [hsum, traceAt_add, hbpre]




lemma centerWord_congr {c d : ℕ → Bool} {t : ℕ} {xs : List Bool}
    (h : CenterWord c t xs) (heq : ∀ i < xs.length, c (t + i) = d (t + i)) :
    CenterWord d t xs := by
  apply List.ext_getElem
  · simp [CenterWord]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hb := centerWord_bit h (i := i) (by simpa using hi2)
    exact (heq i (by simpa using hi2)).symm.trans hb

lemma blocksAt_congr {c d : ℕ → Bool} {H t : ℕ} {ps : List (ℕ × ℕ)}
    (heq : ∀ u, u ≤ H → c u = d u) (h : BlocksAt c t ps)
    (hH : t + blocksLength ps ≤ H) : BlocksAt d t ps := by
  induction ps generalizing t with
  | nil => trivial
  | cons p ps ih =>
      rcases h with ⟨hp, hrest⟩
      rcases hp with ⟨hw, hb, hwhite, hblack, hafter⟩
      simp only [blocksLength, List.map_cons, List.sum_cons] at hH
      have hblock : t + p.1 + p.2 ≤ H := by omega
      refine ⟨?_, ?_⟩
      · refine ⟨hw, hb, ?_, ?_, ?_⟩
        · intro i hi
          rw [← heq (t + i) (by omega)]
          exact hwhite i hi
        · intro i hi
          rw [← heq (t + p.1 + i) (by omega)]
          exact hblack i hi
        · rw [← heq (t + p.1 + p.2) hblock]
          exact hafter
      · apply ih hrest
        simp only [blocksLength]
        omega

lemma leadAt_congr {c d : ℕ → Bool} {H lead : ℕ}
    (heq : ∀ u, u ≤ H → c u = d u) (h : LeadAt c lead) (hH : lead ≤ H) :
    LeadAt d lead := by
  intro i hi
  rw [← heq i (by omega)]
  exact h i hi

lemma leadWord_congr {c d : ℕ → Bool} {H lead : ℕ}
    (heq : ∀ u, u ≤ H → c u = d u) (hH : lead ≤ H) :
    leadWord c lead = leadWord d lead := by
  apply List.ext_getElem
  · simp [leadWord]
  · intro i hi1 hi2
    have hi : i < lead := by simpa [leadWord] using hi1
    simp only [leadWord, List.getElem_map, List.getElem_range]
    rw [heq (i + 1) (by omega)]

/-- Every actual orbit trace is a member of the explicitly generated projected
set for its full center sequence. -/
lemma actual_mem_projected (c : ℕ → Bool) (x : ℕ → ℤ → Bool) (N : ℕ)
    (horb : IsRule30Orbit x) (hc : ∀ t, t ≤ N → x t 0 = c t) :
    actualTrace x N ∈ ProjectedW1Prefixes c N := by
  classical
  let D := centerToBlocks c N
  have hD : D = centerToBlocks c N := rfl
  have htailLen := tailCenter_length_pos D.tail D.white_pos D.whiteBlack_pos
  have hlen : (List.replicate D.lead true ++ blocksCenter D.blocks ++
      tailCenter D.tail).length = N + 1 := by
    simp only [List.length_append, List.length_replicate, blocksCenter_length, htailLen]
    have h := D.total
    omega
  have hcenter : CenterWord c 0 (List.replicate D.lead true ++
      blocksCenter D.blocks ++ tailCenter D.tail) := by
    unfold CenterWord
    rw [hlen]
    simpa [centerList] using D.center_eq
  have hcenterAssoc : CenterWord c 0 (List.replicate D.lead true ++
      (blocksCenter D.blocks ++ tailCenter D.tail)) := by
    simpa only [List.append_assoc] using hcenter
  have hleadCenter := centerWord_append_left hcenterAssoc
  have hrest0 := centerWord_append_right hcenterAssoc
  have hrest : CenterWord c D.lead (blocksCenter D.blocks ++ tailCenter D.tail) := by
    simpa using hrest0
  have hleadAt : LeadAt c D.lead := leadAt_of_centerWord hleadCenter
  have hAt : BlocksAt c D.lead D.blocks := blocksAt_of_centerWord c D.lead D.blocks D.tail
    D.blocks_valid D.done_true_only D.white_pos D.whiteBlack_pos hrest
  have htailCenter : CenterWord c (D.lead + blocksLength D.blocks) (tailCenter D.tail) := by
    have hright := centerWord_append_right hrest
    simpa using hright
  let xc : ℕ → Bool := fun t => x t 0
  have hleadN : D.lead ≤ N := by have h := D.total; omega
  have hblocksN : D.lead + blocksLength D.blocks ≤ N := by have h := D.total; omega
  have hleadAtX : LeadAt xc D.lead :=
    leadAt_congr (fun u hu => (hc u hu).symm) hleadAt hleadN
  have hAtX : BlocksAt xc D.lead D.blocks :=
    blocksAt_congr (fun u hu => (hc u hu).symm) hAt hblocksN
  have htailCenterX : CenterWord xc (D.lead + blocksLength D.blocks) (tailCenter D.tail) := by
    apply centerWord_congr htailCenter
    intro i hi
    apply (hc (D.lead + blocksLength D.blocks + i) (by
      have h := D.total
      rw [htailLen] at hi
      omega)).symm
  rcases actual_nfaEntries_mem xc x horb (fun _ => rfl) D.blocks D.lead hAtX with
    ⟨e, he, heword, hM⟩
  rcases actual_tail_mem xc x horb (fun _ => rfl) D.tail (D.lead + blocksLength D.blocks) e.2
    D.white_pos D.whiteBlack_pos htailCenterX hM with ⟨word, hword, hwordEq⟩
  have hproj : e.1 ++ word ∈ projectedEntries D.blocks D.tail free := by
    apply List.mem_flatMap.mpr
    exact ⟨e, he, List.mem_map.mpr ⟨word, hword, rfl⟩⟩
  have hleadTraceX : actualTrace x D.lead = leadWord xc D.lead :=
    actualTrace_lead xc x horb (fun _ => rfl) D.lead hleadAtX
  have hleadWord : leadWord xc D.lead = leadWord c D.lead :=
    leadWord_congr hc hleadN
  have hleadTrace : actualTrace x D.lead = leadWord c D.lead := hleadTraceX.trans hleadWord
  have hN : D.lead + blocksLength D.blocks + tailLength D.tail = N := D.total
  have hfull : actualTrace x N = leadWord c D.lead ++ (e.1 ++ word) := by
    calc
      actualTrace x N = actualTrace x (D.lead + (blocksLength D.blocks + tailLength D.tail)) := by
        exact congrArg (actualTrace x) (by omega)
      _ = actualTrace x D.lead ++ traceAt x D.lead (blocksLength D.blocks + tailLength D.tail) :=
        actualTrace_add x D.lead (blocksLength D.blocks + tailLength D.tail)
      _ = actualTrace x D.lead ++ (traceAt x D.lead (blocksLength D.blocks) ++
          traceAt x (D.lead + blocksLength D.blocks) (tailLength D.tail)) := by
        rw [traceAt_add]
      _ = leadWord c D.lead ++ (e.1 ++ word) := by
        rw [hleadTrace, ← heword, ← hwordEq]
  change actualTrace x N ∈ (((projectedEntries (centerToBlocks c N).blocks
    (centerToBlocks c N).tail free).map (fun word =>
      leadWord c (centerToBlocks c N).lead ++ word)).toFinset)
  rw [← hD]
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  exact ⟨e.1 ++ word, hproj, hfull.symm⟩

lemma actualTrace_mem_actualW1Prefixes (c : ℕ → Bool) (x : ℕ → ℤ → Bool) (N : ℕ)
    (horb : IsRule30Orbit x) (hc : ∀ t, x t 0 = c t) :
    actualTrace x N ∈ actualW1Prefixes c N := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨actual_mem_projected c x N horb (fun t _ => hc t), ?_⟩
  exact ⟨actualTrace_length x N, x, horb, hc, rfl⟩

/-- Universal actual-orbit prefix bound for a completely specified center. -/
theorem universal_W1_prefix_card_bound_base_339_250 (c : ℕ → Bool) (N : ℕ) :
    ((actualW1Prefixes c N).card : ℚ) ≤ (100 / 37 : ℚ) * rQ ^ N := by
  classical
  have hsub : actualW1Prefixes c N ⊆ ProjectedW1Prefixes c N := by
    intro word hword
    exact (Finset.mem_filter.mp hword).1
  have hcard : (actualW1Prefixes c N).card ≤ (ProjectedW1Prefixes c N).card :=
    Finset.card_le_card hsub
  have hcardQ : ((actualW1Prefixes c N).card : ℚ) ≤
      ((ProjectedW1Prefixes c N).card : ℚ) := by exact_mod_cast hcard
  exact le_trans hcardQ (projected_W1_prefix_card_bound c N)



/-- Extend a known length-`N` center prefix by a constant lookahead bit. -/
def centerExtension (c : ℕ → Bool) (N : ℕ) (b : Bool) (t : ℕ) : Bool :=
  if t < N then c t else b

/-- Actual prefixes when only `c 0 ... c (N-1)` are specified and the required
lookahead bit `c N` is free. -/
noncomputable def FinitePrefixW1Prefixes (c : ℕ → Bool) (N : ℕ) : Finset (List Bool) := by
  classical
  exact ((ProjectedW1Prefixes (centerExtension c N false) N) ∪
    (ProjectedW1Prefixes (centerExtension c N true) N)).filter (fun word : List Bool =>
      word.length = N ∧ ∃ x : ℕ → ℤ → Bool, IsRule30Orbit x ∧
        (∀ t, t < N → x t 0 = c t) ∧ actualTrace x N = word)

lemma actualTrace_mem_finitePrefix (c : ℕ → Bool) (x : ℕ → ℤ → Bool) (N : ℕ)
    (horb : IsRule30Orbit x) (hc : ∀ t, t < N → x t 0 = c t) :
    actualTrace x N ∈ FinitePrefixW1Prefixes c N := by
  classical
  apply Finset.mem_filter.mpr
  have hcExt (b : Bool) (hb : x N 0 = b) :
      ∀ t, t ≤ N → x t 0 = centerExtension c N b t := by
    intro t ht
    by_cases hlt : t < N
    · simp [centerExtension, hlt, hc t hlt]
    · have htN : t = N := by omega
      subst t
      simp [centerExtension, hb]
  have hmem : actualTrace x N ∈ ProjectedW1Prefixes (centerExtension c N false) N ∪
      ProjectedW1Prefixes (centerExtension c N true) N := by
    cases hb : x N 0 with
    | false =>
        apply Finset.mem_union_left
        exact actual_mem_projected (centerExtension c N false) x N horb (hcExt false hb)
    | true =>
        apply Finset.mem_union_right
        exact actual_mem_projected (centerExtension c N true) x N horb (hcExt true hb)
  exact ⟨hmem, actualTrace_length x N, x, horb, hc, rfl⟩

/-- Universal actual-orbit prefix bound when the final lookahead center bit is
not part of the input. -/
theorem universal_W1_prefix_card_bound_finite_prefix_base_339_250 (c : ℕ → Bool) (N : ℕ) :
    ((FinitePrefixW1Prefixes c N).card : ℚ) ≤ (200 / 37 : ℚ) * rQ ^ N := by
  classical
  have hsub : FinitePrefixW1Prefixes c N ⊆
      ProjectedW1Prefixes (centerExtension c N false) N ∪
        ProjectedW1Prefixes (centerExtension c N true) N := by
    intro word hword
    exact (Finset.mem_filter.mp hword).1
  have hcard : (FinitePrefixW1Prefixes c N).card ≤
      (ProjectedW1Prefixes (centerExtension c N false) N).card +
        (ProjectedW1Prefixes (centerExtension c N true) N).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcardQ : ((FinitePrefixW1Prefixes c N).card : ℚ) ≤
      ((ProjectedW1Prefixes (centerExtension c N false) N).card : ℚ) +
        ((ProjectedW1Prefixes (centerExtension c N true) N).card : ℚ) := by
    exact_mod_cast hcard
  calc
    ((FinitePrefixW1Prefixes c N).card : ℚ) ≤
        ((ProjectedW1Prefixes (centerExtension c N false) N).card : ℚ) +
          ((ProjectedW1Prefixes (centerExtension c N true) N).card : ℚ) := hcardQ
    _ ≤ (100 / 37 : ℚ) * rQ ^ N + (100 / 37 : ℚ) * rQ ^ N :=
      add_le_add (projected_W1_prefix_card_bound (centerExtension c N false) N)
        (projected_W1_prefix_card_bound (centerExtension c N true) N)
    _ = (200 / 37 : ℚ) * rQ ^ N := by ring



theorem universal_W1_prefix_card_bound (c : ℕ → Bool) (N : ℕ) :
    ((actualW1Prefixes c N).card : ℚ) ≤ (100 / 37 : ℚ) * TightBound.rTightQ ^ N := by
  classical
  have hsub : actualW1Prefixes c N ⊆ ProjectedW1Prefixes c N := by
    intro word hword
    exact (Finset.mem_filter.mp hword).1
  have hcard : (actualW1Prefixes c N).card ≤ (ProjectedW1Prefixes c N).card :=
    Finset.card_le_card hsub
  have hcardQ : ((actualW1Prefixes c N).card : ℚ) ≤
      ((ProjectedW1Prefixes c N).card : ℚ) := by exact_mod_cast hcard
  exact le_trans hcardQ (projected_W1_prefix_card_bound_tight c N)



theorem universal_W1_prefix_card_bound_finite_prefix (c : ℕ → Bool) (N : ℕ) :
    ((FinitePrefixW1Prefixes c N).card : ℚ) ≤ (200 / 37 : ℚ) * TightBound.rTightQ ^ N := by
  classical
  have hsub : FinitePrefixW1Prefixes c N ⊆
      ProjectedW1Prefixes (centerExtension c N false) N ∪
        ProjectedW1Prefixes (centerExtension c N true) N := by
    intro word hword
    exact (Finset.mem_filter.mp hword).1
  have hcard : (FinitePrefixW1Prefixes c N).card ≤
      (ProjectedW1Prefixes (centerExtension c N false) N).card +
        (ProjectedW1Prefixes (centerExtension c N true) N).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcardQ : ((FinitePrefixW1Prefixes c N).card : ℚ) ≤
      ((ProjectedW1Prefixes (centerExtension c N false) N).card : ℚ) +
        ((ProjectedW1Prefixes (centerExtension c N true) N).card : ℚ) := by
    exact_mod_cast hcard
  calc
    ((FinitePrefixW1Prefixes c N).card : ℚ) ≤
        ((ProjectedW1Prefixes (centerExtension c N false) N).card : ℚ) +
          ((ProjectedW1Prefixes (centerExtension c N true) N).card : ℚ) := hcardQ
    _ ≤ (100 / 37 : ℚ) * TightBound.rTightQ ^ N + (100 / 37 : ℚ) * TightBound.rTightQ ^ N :=
      add_le_add (projected_W1_prefix_card_bound_tight (centerExtension c N false) N)
        (projected_W1_prefix_card_bound_tight (centerExtension c N true) N)
    _ = (200 / 37 : ℚ) * TightBound.rTightQ ^ N := by ring



#print axioms Rule30Claim3.projected_card_le_length
#print axioms Rule30Claim3.projected_W1_prefix_card_bound

#print axioms Rule30Claim3.centerList_succ
#print axioms Rule30Claim3.centerList_length
#print axioms Rule30Claim3.actualTrace_length
#print axioms Rule30Claim3.existsDecomp


/- Axiom reports for the actual-orbit inclusion and finite-prefix wrappers. -/
#print axioms Rule30Claim3.centerWord_bit
#print axioms Rule30Claim3.centerWord_append_left
#print axioms Rule30Claim3.centerWord_append_right
#print axioms Rule30Claim3.centerWord_head
#print axioms Rule30Claim3.blocksTail_head_false
#print axioms Rule30Claim3.blocksAt_of_centerWord
#print axioms Rule30Claim3.leadAt_of_centerWord
#print axioms Rule30Claim3.actualTrace_lead
#print axioms Rule30Claim3.actual_processEntries_mem
#print axioms Rule30Claim3.actual_nfaEntries_mem
#print axioms Rule30Claim3.chainFrom_traceAt
#print axioms Rule30Claim3.actual_tail_mem
#print axioms Rule30Claim3.centerWord_congr
#print axioms Rule30Claim3.blocksAt_congr
#print axioms Rule30Claim3.leadAt_congr
#print axioms Rule30Claim3.leadWord_congr
#print axioms Rule30Claim3.actual_mem_projected
#print axioms Rule30Claim3.actualTrace_mem_actualW1Prefixes
#print axioms Rule30Claim3.universal_W1_prefix_card_bound_base_339_250
#print axioms Rule30Claim3.actualTrace_mem_finitePrefix
#print axioms Rule30Claim3.universal_W1_prefix_card_bound_finite_prefix_base_339_250

#print axioms Rule30Claim3.tight_MbQ_eq
#print axioms Rule30Claim3.projected_W1_prefix_card_bound_tight
#print axioms Rule30Claim3.universal_W1_prefix_card_bound
#print axioms Rule30Claim3.universal_W1_prefix_card_bound_finite_prefix
#print axioms Rule30Claim3.filter_map_mode
#print axioms Rule30Claim3.filter_map_mode_ne
#print axioms Rule30Claim3.filter_map_prefix
#print axioms Rule30Claim3.countMode_cons
#print axioms Rule30Claim3.countMode_stepEntries_cons
#print axioms Rule30Claim3.projectedEntries_length_eq_blockVecN
#print axioms Rule30Claim3.selectWhites_map_false

end Rule30Claim3
