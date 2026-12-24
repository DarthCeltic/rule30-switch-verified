/-
  Audit of Claim 3: exact rational matrix inequality, product bound, and
  the sharp periodic 0001 projection count.

  Conventions used in the accompanying proof:
  * r = 339/250, v = (50, 37)^T.
  * M_{w,1} = [[1,w],[1,w-1]], and M_{w,b} = [[w+1,0],[w,0]] for b >= 2.
  * These matrices are ROW transition matrices for a two-state automaton:
      state 0 = unrestricted first-bit state at the beginning of a white run,
      state 1 = E1 at the start of the white run forced to 0 by Claim 2.
    The column inequality M v <= r^(w+b) v is used for backward suffix
    weights (equivalently, transposed forward orientation), not as a forward
    row-count invariant.
-/
import Mathlib

open Matrix
open Filter Topology

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ### Exact rational matrix inequality -/

def rQ : ℚ := 339 / 250

def vQ : Fin 2 → ℚ := ![50, 37]

def M1Q (w : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, (w : ℚ); 1, (w : ℚ) - 1]

def MbQ (w b : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  if b = 1 then M1Q w else !![((w : ℚ) + 1), 0; (w : ℚ), 0]

lemma boundA (w : ℕ) (hw : 1 ≤ w) :
    37 * (w : ℚ) + 50 ≤ 50 * rQ ^ (w + 1) := by
  let P : ℕ → Prop := fun n => 37 * (n : ℚ) + 50 ≤ 50 * rQ ^ (n + 1)
  have hbase2 : P 2 := by norm_num [P, rQ]
  have hstep : ∀ n, 2 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 50 * rQ ^ (n + 1)
    have hX : 37 * (n : ℚ) + 50 ≤ X := h
    have hfac : 37 ≤ (rQ - 1) * (37 * (n : ℚ) + 50) := by
      have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rQ - 1 = 89 / 250 := by norm_num [rQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rQ - 1 := by norm_num [rQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : 37 ≤ (rQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rQ]) _)
    have hstepX : X + 37 ≤ rQ * X := by nlinarith
    calc
      37 * ((n + 1 : ℕ) : ℚ) + 50 = (37 * (n : ℚ) + 50) + 37 := by
        push_cast; ring
      _ ≤ X + 37 := by linarith
      _ ≤ rQ * X := hstepX
      _ = 50 * rQ ^ (n + 1 + 1) := by
        dsimp [X]
        rw [pow_succ]
        ring
  by_cases h1 : w = 1
  · subst w
    norm_num [P, rQ]
  · have hw2 : 2 ≤ w := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase2
      (fun n hn ih => hstep n hn ih) w hw2

lemma boundB (w : ℕ) (hw : 1 ≤ w) :
    37 * (w : ℚ) + 13 ≤ 37 * rQ ^ (w + 1) := by
  let P : ℕ → Prop := fun n => 37 * (n : ℚ) + 13 ≤ 37 * rQ ^ (n + 1)
  have hbase3 : P 3 := by norm_num [P, rQ]
  have hstep : ∀ n, 3 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 37 * rQ ^ (n + 1)
    have hX : 37 * (n : ℚ) + 13 ≤ X := h
    have hfac : 37 ≤ (rQ - 1) * (37 * (n : ℚ) + 13) := by
      have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rQ - 1 = 89 / 250 := by norm_num [rQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rQ - 1 := by norm_num [rQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : 37 ≤ (rQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rQ]) _)
    have hstepX : X + 37 ≤ rQ * X := by nlinarith
    calc
      37 * ((n + 1 : ℕ) : ℚ) + 13 = (37 * (n : ℚ) + 13) + 37 := by
        push_cast; ring
      _ ≤ X + 37 := by linarith
      _ ≤ rQ * X := hstepX
      _ = 37 * rQ ^ (n + 1 + 1) := by
        dsimp [X]
        rw [pow_succ]
        ring
  rcases w with _ | _ | _ | w
  · omega
  · norm_num [P, rQ]
  · norm_num [P, rQ]
  · have hw3 : 3 ≤ w + 3 := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase3
      (fun n hn ih => hstep n hn ih) (w + 3) hw3

lemma boundC (w : ℕ) (hw : 1 ≤ w) :
    (w : ℚ) + 1 ≤ rQ ^ (w + 2) := by
  let P : ℕ → Prop := fun n => (n : ℚ) + 1 ≤ rQ ^ (n + 2)
  have hbase2 : P 2 := by norm_num [P, rQ]
  have hstep : ∀ n, 2 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := rQ ^ (n + 2)
    have hX : (n : ℚ) + 1 ≤ X := h
    have hfac : (1 : ℚ) ≤ (rQ - 1) * ((n : ℚ) + 1) := by
      have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rQ - 1 = 89 / 250 := by norm_num [rQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rQ - 1 := by norm_num [rQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : (1 : ℚ) ≤ (rQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact pow_nonneg (by norm_num [rQ]) _
    have hstepX : X + 1 ≤ rQ * X := by nlinarith
    calc
      ((n + 1 : ℕ) : ℚ) + 1 = ((n : ℚ) + 1) + 1 := by
        push_cast; ring
      _ ≤ X + 1 := by linarith
      _ ≤ rQ * X := hstepX
      _ = rQ ^ (n + 2 + 1) := by
        dsimp [X]
        exact (pow_succ' rQ (n + 2)).symm
      _ = rQ ^ (n + 1 + 2) := by congr 1
  by_cases h1 : w = 1
  · subst w
    norm_num [P, rQ]
  · have hw2 : 2 ≤ w := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase2
      (fun n hn ih => hstep n hn ih) w hw2

lemma boundD (w : ℕ) (hw : 1 ≤ w) :
    50 * (w : ℚ) ≤ 37 * rQ ^ (w + 2) := by
  let P : ℕ → Prop := fun n => 50 * (n : ℚ) ≤ 37 * rQ ^ (n + 2)
  have hbase3 : P 3 := by norm_num [P, rQ]
  have hstep : ∀ n, 3 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 37 * rQ ^ (n + 2)
    have hX : 50 * (n : ℚ) ≤ X := h
    have hfac : (50 : ℚ) ≤ (rQ - 1) * (50 * (n : ℚ)) := by
      have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rQ - 1 = 89 / 250 := by norm_num [rQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rQ - 1 := by norm_num [rQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : (50 : ℚ) ≤ (rQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rQ]) _)
    have hstepX : X + 50 ≤ rQ * X := by nlinarith
    calc
      50 * ((n + 1 : ℕ) : ℚ) = 50 * (n : ℚ) + 50 := by
        push_cast; ring
      _ ≤ X + 50 := by linarith
      _ ≤ rQ * X := hstepX
      _ = 37 * rQ ^ (n + 2 + 1) := by
        dsimp [X]
        conv_rhs => rw [pow_succ']
        ring
      _ = 37 * rQ ^ (n + 1 + 2) := by congr 1
  rcases w with _ | _ | _ | w
  · omega
  · norm_num [P, rQ]
  · norm_num [P, rQ]
  · have hw3 : 3 ≤ w + 3 := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase3
      (fun n hn ih => hstep n hn ih) (w + 3) hw3

lemma M1Q_mulVec (w : ℕ) :
    M1Q w *ᵥ vQ = ![37 * (w : ℚ) + 50, 37 * (w : ℚ) + 13] := by
  ext i
  fin_cases i <;>
    simp [M1Q, vQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma MbQ_mulVec (w b : ℕ) (hb : b ≠ 1) :
    MbQ w b *ᵥ vQ = ![50 * ((w : ℚ) + 1), 50 * (w : ℚ)] := by
  ext i
  fin_cases i <;>
    simp [MbQ, hb, vQ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Exact rational componentwise inequality for every w,b >= 1. -/
theorem matrix_bound (w b : ℕ) (hw : 1 ≤ w) (hb : 1 ≤ b) :
    ∀ i : Fin 2, (MbQ w b *ᵥ vQ) i ≤ rQ ^ (w + b) * vQ i := by
  intro i
  by_cases hb1 : b = 1
  · subst b
    have hmat : MbQ w 1 *ᵥ vQ = ![37 * (w : ℚ) + 50, 37 * (w : ℚ) + 13] := by
      simpa [MbQ] using M1Q_mulVec w
    rw [hmat]
    fin_cases i
    · simp [vQ]
      simpa [vQ, mul_comm] using boundA w hw
    · simp [vQ]
      simpa [vQ, mul_comm] using boundB w hw
  · have hb2 : 2 ≤ b := by omega
    rw [MbQ_mulVec w b hb1]
    have hpow1 : rQ ^ (w + 2) ≤ rQ ^ (w + b) := by
      apply pow_le_pow_right₀
      · norm_num [rQ]
      · omega
    have hC := boundC w hw
    have hD := boundD w hw
    fin_cases i
    · simp [vQ]
      have h1 : 50 * ((w : ℚ) + 1) ≤ 50 * rQ ^ (w + 2) := by linarith
      have h2 : 50 * rQ ^ (w + 2) ≤ 50 * rQ ^ (w + b) := by nlinarith
      linarith
    · simp [vQ]
      have h1 : 50 * (w : ℚ) ≤ 37 * rQ ^ (w + 2) := hD
      have h2 : 37 * rQ ^ (w + 2) ≤ 37 * rQ ^ (w + b) := by nlinarith
      linarith

/-! ### Nonnegative product propagation and partial-tail amortization -/

lemma MbQ_nonneg (w b : ℕ) (hw : 1 ≤ w) : ∀ i j : Fin 2, 0 ≤ MbQ w b i j := by
  intro i j
  by_cases hb1 : b = 1
  · subst b
    fin_cases i <;> fin_cases j <;> simp [M1Q, MbQ]
    · have : (0 : ℚ) ≤ (w : ℚ) := by positivity
      linarith
  · simp [MbQ, hb1]
    fin_cases i <;> fin_cases j <;> (simp [MbQ, hb1]; try positivity)

lemma mulVec_le_mulVec {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : ∀ i j, 0 ≤ A i j) {x y : Fin 2 → ℚ} (hxy : ∀ j, x j ≤ y j) :
    ∀ i, (A *ᵥ x) i ≤ (A *ᵥ y) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hxy j) (hA i j)

/-- Product bound: every block transition product applied to v grows by r^(total length). -/
theorem product_bound (blocks : List (ℕ × ℕ))
    (hblocks : ∀ p ∈ blocks, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∀ i : Fin 2,
      (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ vQ) i ≤
        rQ ^ ((blocks.map (fun p => p.1 + p.2)).sum) * vQ i := by
  induction blocks with
  | nil =>
      intro i
      simp [vQ, Matrix.one_mulVec]
  | cons p rest ih =>
      have hp : 1 ≤ p.1 ∧ 1 ≤ p.2 := hblocks p (by simp)
      have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ 1 ≤ q.2 := by
        intro q hq; exact hblocks q (by simp [hq])
      have ih' := ih hrest
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hA0 : ∀ i j, 0 ≤ MbQ p.1 p.2 i j := MbQ_nonneg p.1 p.2 hp.1
      intro i
      rw [← Matrix.mulVec_mulVec vQ (MbQ p.1 p.2)
        ((rest.map (fun q => MbQ q.1 q.2)).prod)]
      have h2 : (MbQ p.1 p.2 *ᵥ
          (((rest.map (fun q => MbQ q.1 q.2)).prod) *ᵥ vQ)) i ≤
          (MbQ p.1 p.2 *ᵥ
            (rQ ^ ((rest.map (fun q => q.1 + q.2)).sum) • vQ)) i := by
        apply mulVec_le_mulVec hA0
        intro j
        simpa [Pi.smul_apply, smul_eq_mul] using ih' j
      have h2' : (MbQ p.1 p.2 *ᵥ
          (((rest.map (fun q => MbQ q.1 q.2)).prod) *ᵥ vQ)) i ≤
          (rQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
            (MbQ p.1 p.2 *ᵥ vQ)) i := by
        simpa [Matrix.mulVec_smul] using h2
      have h3 : (rQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
          (MbQ p.1 p.2 *ᵥ vQ)) i ≤
          (rQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
            (rQ ^ (p.1 + p.2) • vQ)) i := by
        apply mul_le_mul_of_nonneg_left _
          (pow_nonneg (by norm_num [rQ]) _)
        exact matrix_bound p.1 p.2 hp.1 hp.2 i
      have h4 : (rQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
          (rQ ^ (p.1 + p.2) • vQ)) i =
          rQ ^ (p.1 + p.2 + (rest.map (fun q => q.1 + q.2)).sum) * vQ i := by
        simp [Pi.smul_apply, smul_eq_mul, pow_add]
        ring
      exact le_trans h2' (le_trans h3 (le_of_eq h4))

/-- Partial zero-run or terminal block tail bound: T+1 <= 2 r^T. -/
lemma tail_bound (T : ℕ) : (T : ℚ) + 1 ≤ 2 * rQ ^ T := by
  let P : ℕ → Prop := fun n => (n : ℚ) + 1 ≤ 2 * rQ ^ n
  have hbase2 : P 2 := by norm_num [P, rQ]
  have hstep : ∀ n, 2 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 2 * rQ ^ n
    have hX : (n : ℚ) + 1 ≤ X := h
    have hfac : (1 : ℚ) ≤ (rQ - 1) * ((n : ℚ) + 1) := by
      have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rQ - 1 = 89 / 250 := by norm_num [rQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rQ - 1 := by norm_num [rQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : (1 : ℚ) ≤ (rQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rQ]) _)
    have hstepX : X + 1 ≤ rQ * X := by nlinarith
    calc
      ((n + 1 : ℕ) : ℚ) + 1 = ((n : ℚ) + 1) + 1 := by
        push_cast; ring
      _ ≤ X + 1 := by linarith
      _ ≤ rQ * X := hstepX
      _ = 2 * rQ ^ (n + 1) := by
        dsimp [X]
        rw [pow_succ]
        ring
  have h01 : ∀ n, n ≤ 1 → P n := by
    intro n hn
    interval_cases n <;> norm_num [P, rQ]
  by_cases hw : T ≤ 1
  · exact h01 T hw
  · have h2 : 2 ≤ T := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase2
      (fun n hn ih => hstep n hn ih) T h2

/-- The product of the nonnegative block matrices is nonnegative. -/
lemma block_prod_nonneg (blocks : List (ℕ × ℕ))
    (hblocks : ∀ p ∈ blocks, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∀ i j : Fin 2, 0 ≤ ((blocks.map (fun p => MbQ p.1 p.2)).prod) i j := by
  induction blocks with
  | nil =>
      intro i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons p rest ih =>
      have hp : 1 ≤ p.1 ∧ 1 ≤ p.2 := hblocks p (by simp)
      have hrest : ∀ q ∈ rest, 1 ≤ q.1 ∧ 1 ≤ q.2 := by
        intro q hq; exact hblocks q (by simp [hq])
      simp only [List.map_cons, List.prod_cons]
      intro i j
      rw [Matrix.mul_apply]
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (MbQ_nonneg p.1 p.2 hp.1 i k) (ih hrest k j)

/-- Generic all-block/partial-tail accounting with the free initial state.
If `q` bounds the numbers of completions of a partial final segment of length
`T`, then the first-component suffix count is at most `(100/37) r^(S+T)`.
This is the uniform constant used for every center sequence after its block
decomposition; actual Rule-30-compatible words form a subset. -/
theorem uniform_block_tail_bound (blocks : List (ℕ × ℕ)) (T : ℕ) (q : Fin 2 → ℚ)
    (hblocks : ∀ p ∈ blocks, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hq : ∀ i, q i ≤ (T : ℚ) + 1) :
    (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ q) 0 ≤
      (100 / 37 : ℚ) * rQ ^ ((blocks.map (fun p => p.1 + p.2)).sum + T) := by
  have hT : (0 : ℚ) ≤ rQ ^ T := pow_nonneg (by norm_num [rQ]) _
  have hq' : ∀ j, q j ≤ ((2 * rQ ^ T) / 37) • vQ j := by
    intro j
    have hqj : q j ≤ 2 * rQ ^ T := le_trans (hq j) (tail_bound T)
    fin_cases j
    · simp [vQ]
      calc
        q 0 ≤ 2 * rQ ^ T := hqj
        _ ≤ (2 * rQ ^ T) / 37 * 50 := by nlinarith [hT]
    · simp [vQ]
      convert hqj using 1 <;> ring_nf <;> simp
  have hprod0 : (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ q) 0 ≤
      (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
        ((2 * rQ ^ T) / 37) • vQ) 0 := by
    exact (mulVec_le_mulVec (block_prod_nonneg blocks hblocks) hq') 0
  have hscale : (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
        ((2 * rQ ^ T) / 37) • vQ) 0 =
      ((2 * rQ ^ T) / 37) *
        (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ vQ) 0 := by
    simp [Matrix.mulVec_smul]
  have hbound := product_bound blocks hblocks 0
  calc
    (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ q) 0
        ≤ (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
          ((2 * rQ ^ T) / 37) • vQ) 0 := hprod0
    _ = ((2 * rQ ^ T) / 37) *
        (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ vQ) 0 := hscale
    _ ≤ ((2 * rQ ^ T) / 37) *
        (rQ ^ ((blocks.map (fun p => p.1 + p.2)).sum) * 50) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [vQ] using hbound
    _ = (100 / 37 : ℚ) * rQ ^
        ((blocks.map (fun p => p.1 + p.2)).sum + T) := by
      rw [pow_add]
      ring

/-- Orientation warning: the row-forward componentwise bound with v=(50,37) is false. -/
theorem forward_row_bound_fails :
    224 > rQ ^ 4 * 37 := by
  norm_num [rQ]

/-! ### Exact 0001 periodic count and its algebraic growth rate -/

lemma M31_sq : M1Q 3 * M1Q 3 = (3 : ℚ) • M1Q 3 + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M1Q] <;> norm_num

lemma M31_pow_rec (k : ℕ) :
    (M1Q 3) ^ (k + 2) = (3 : ℚ) • (M1Q 3) ^ (k + 1) + (M1Q 3) ^ k := by
  induction k with
  | zero =>
      simpa [pow_two] using M31_sq
  | succ k ih =>
      calc
        (M1Q 3) ^ (k + 1 + 2) = (M1Q 3) ^ (k + 2) * M1Q 3 := by rw [pow_succ]
        _ = ((3 : ℚ) • (M1Q 3) ^ (k + 1) + (M1Q 3) ^ k) * M1Q 3 := by rw [ih]
        _ = (3 : ℚ) • ((M1Q 3) ^ (k + 1) * M1Q 3) +
              (M1Q 3) ^ k * M1Q 3 := by
              rw [Matrix.add_mul, Matrix.smul_mul]
        _ = (3 : ℚ) • (M1Q 3) ^ (k + 1 + 1) + (M1Q 3) ^ (k + 1) := by
              rw [← pow_succ, ← pow_succ]

/-- Number of Laws 1-2 compatible W1 prefixes for (0001)^k (horizon 4k). -/
def a0001 (k : ℕ) : ℚ := ((M1Q 3) ^ k *ᵥ ![1, 1]) 0

lemma a0001_rec (k : ℕ) :
    a0001 (k + 2) = 3 * a0001 (k + 1) + a0001 k := by
  unfold a0001
  rw [M31_pow_rec k, Matrix.add_mulVec, Matrix.smul_mulVec]
  simp [Pi.add_apply, smul_eq_mul]

lemma a0001_0 : a0001 0 = 1 := by simp [a0001]
lemma a0001_1 : a0001 1 = 4 := by
  simp [a0001, M1Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num
lemma a0001_2 : a0001 2 = 13 := by
  have h := a0001_rec 0; rw [a0001_0, a0001_1] at h; norm_num at h; exact h
lemma a0001_3 : a0001 3 = 43 := by
  have h := a0001_rec 1; rw [a0001_1, a0001_2] at h; norm_num at h; exact h
lemma a0001_4 : a0001 4 = 142 := by
  have h := a0001_rec 2; rw [a0001_2, a0001_3] at h; norm_num at h; exact h
lemma a0001_5 : a0001 5 = 469 := by
  have h := a0001_rec 3; rw [a0001_3, a0001_4] at h; norm_num at h; exact h
lemma a0001_6 : a0001 6 = 1549 := by
  have h := a0001_rec 4; rw [a0001_4, a0001_5] at h; norm_num at h; exact h
lemma a0001_7 : a0001 7 = 5116 := by
  have h := a0001_rec 5; rw [a0001_5, a0001_6] at h; norm_num at h; exact h

noncomputable def rR : ℝ := 339 / 250
noncomputable def lam31 : ℝ := (3 + Real.sqrt 13) / 2

lemma lam31_quad : lam31 ^ 2 = 3 * lam31 + 1 := by
  unfold lam31
  have h13 : (Real.sqrt 13) ^ 2 = (13 : ℝ) := by
    rw [Real.sq_sqrt]; norm_num
  ring_nf
  nlinarith [h13]

/-- Even without logarithms: the 339/250 rate is strictly above the 0001 rate. -/
lemma r_fourth_gt_lam31 : lam31 < rR ^ 4 := by
  unfold lam31 rR
  have h13 : (Real.sqrt 13) ^ 2 = (13 : ℝ) := by
    rw [Real.sq_sqrt]; norm_num
  have hsqrt_nonneg : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  have hleft : 0 ≤ 2 * ((339 : ℝ) / 250) ^ 4 - 3 := by norm_num
  have hsquare : 13 < (2 * ((339 : ℝ) / 250) ^ 4 - 3) ^ 2 := by norm_num
  nlinarith


/-! ### Exact closed form and entropy limit for the 0001 sequence -/

noncomputable def mu31 : ℝ := (3 - Real.sqrt 13) / 2
noncomputable def alpha31 : ℝ := (5 + Real.sqrt 13) / (2 * Real.sqrt 13)
noncomputable def beta31 : ℝ := (Real.sqrt 13 - 5) / (2 * Real.sqrt 13)

lemma sqrt13_sq : (Real.sqrt 13)^2 = (13 : ℝ) := by
  rw [Real.sq_sqrt]; norm_num
lemma sqrt13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
lemma lam31_pos : 0 < lam31 := by unfold lam31; positivity
lemma mu31_lt_lam31 : mu31 < lam31 := by
  unfold mu31 lam31; nlinarith [sqrt13_pos]
lemma neg_mu31_lt_lam31 : -mu31 < lam31 := by
  unfold mu31 lam31; nlinarith [sqrt13_pos]
lemma abs_mu31_lt_lam31 : |mu31| < lam31 := by
  rw [abs_lt]; constructor <;> linarith [mu31_lt_lam31, neg_mu31_lt_lam31]
lemma mu31_quad : mu31^2 = 3*mu31 + 1 := by
  unfold mu31; ring_nf; nlinarith [sqrt13_sq]
lemma alpha_add_beta : alpha31 + beta31 = 1 := by
  unfold alpha31 beta31
  have h : Real.sqrt 13 ≠ 0 := ne_of_gt sqrt13_pos
  field_simp [h]
  nlinarith [sqrt13_sq]
lemma alpha_mul_lam_add : alpha31 * lam31 + beta31 * mu31 = 4 := by
  unfold alpha31 beta31 lam31 mu31
  have h : Real.sqrt 13 ≠ 0 := ne_of_gt sqrt13_pos
  field_simp [h]
  ring_nf

noncomputable def closed0001 (k : ℕ) : ℝ :=
  alpha31 * lam31^k + beta31 * mu31^k

lemma closed0001_rec (k : ℕ) :
    closed0001 (k+2) = 3*closed0001 (k+1) + closed0001 k := by
  unfold closed0001
  rw [pow_add lam31 k 2, pow_add mu31 k 2, pow_add lam31 k 1, pow_add mu31 k 1]
  rw [lam31_quad, mu31_quad]
  ring

lemma closed0001_zero : closed0001 0 = 1 := by
  unfold closed0001
  simp [alpha_add_beta]
lemma closed0001_one : closed0001 1 = 4 := by
  unfold closed0001
  simpa using alpha_mul_lam_add

lemma closed0001_pos (k : ℕ) : 0 < closed0001 k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [closed0001_zero]; norm_num
  | one => rw [closed0001_one]; norm_num
  | more n ih0 ih1 =>
      rw [closed0001_rec]
      nlinarith

lemma a0001_cast_rec (k : ℕ) :
    ((a0001 (k+2) : ℚ) : ℝ) =
      3 * ((a0001 (k+1) : ℚ) : ℝ) + ((a0001 k : ℚ) : ℝ) := by
  rw [a0001_rec k]
  push_cast
  ring

lemma a0001_eq_closed (k : ℕ) : ((a0001 k : ℚ) : ℝ) = closed0001 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [a0001_0, closed0001_zero]
  | one => simp [a0001_1, closed0001_one]
  | more n ih0 ih1 =>
      rw [a0001_cast_rec n, ih0, ih1, closed0001_rec]

lemma a0001_pos (k : ℕ) : 0 < (a0001 k : ℝ) := by
  rw [a0001_eq_closed]
  exact closed0001_pos k

lemma closed0001_div_pow (k : ℕ) :
    closed0001 k / lam31^k = alpha31 + beta31 * (mu31 / lam31)^k := by
  unfold closed0001
  have hl : lam31 ≠ 0 := ne_of_gt lam31_pos
  field_simp [pow_ne_zero k hl]
  rw [div_pow]
  field_simp [pow_ne_zero k hl]

lemma ratio_abs_lt_one : |mu31 / lam31| < 1 := by
  rw [abs_div, abs_of_pos lam31_pos]
  exact (div_lt_one lam31_pos).mpr (by
    simpa using abs_mu31_lt_lam31)

lemma a0001_ratio_tendsto :
    Tendsto (fun k : ℕ => (a0001 k : ℝ) / lam31^k) atTop (nhds alpha31) := by
  have hpow : Tendsto (fun k : ℕ => (mu31 / lam31)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one ratio_abs_lt_one
  have h := (tendsto_const_nhds (x := alpha31)).add
    ((tendsto_const_nhds (x := beta31)).mul hpow)
  have hfun : (fun k : ℕ => alpha31 + beta31 * (mu31 / lam31)^k)
      = (fun k : ℕ => (a0001 k : ℝ) / lam31^k) := by
    funext k
    rw [a0001_eq_closed]
    exact (closed0001_div_pow k).symm
  rw [hfun] at h
  simpa using h

lemma alpha31_pos : 0 < alpha31 := by
  unfold alpha31
  positivity

lemma a0001_log_ratio_tendsto :
    Tendsto (fun k : ℕ => Real.log ((a0001 k : ℝ) / lam31^k)) atTop
      (nhds (Real.log alpha31)) := by
  have hcont : ContinuousAt Real.log alpha31 :=
    Real.continuousAt_log (ne_of_gt alpha31_pos)
  exact hcont.tendsto.comp a0001_ratio_tendsto

/-- Exact natural-log entropy limit for the 0001 family. -/
lemma a0001_log_tendsto :
    Tendsto (fun k : ℕ => Real.log (a0001 k : ℝ) / (4 * (k : ℝ))) atTop
      (nhds (Real.log lam31 / 4)) := by
  have hlog := a0001_log_ratio_tendsto
  have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hmul : Tendsto (fun k : ℕ => ((1 : ℝ)/(k:ℝ)) *
      Real.log ((a0001 k : ℝ) / lam31^k)) atTop (nhds 0) := by
    simpa using hinv.mul hlog
  have hlim2 : Tendsto (fun k : ℕ => (1/4 : ℝ) * (((1 : ℝ)/(k:ℝ)) *
      Real.log ((a0001 k : ℝ) / lam31^k))) atTop (nhds 0) := by
    simpa using hmul.const_mul (1/4 : ℝ)
  have hlim : Tendsto (fun k : ℕ => Real.log lam31 / 4 +
      (1/4 : ℝ) * (((1 : ℝ)/(k:ℝ)) *
        Real.log ((a0001 k : ℝ) / lam31^k))) atTop (nhds (Real.log lam31 / 4)) := by
    simpa using (tendsto_const_nhds (x := Real.log lam31 / 4)).add hlim2
  have heq : (fun k : ℕ => Real.log (a0001 k : ℝ) / (4 * (k : ℝ)))
      =ᶠ[atTop] (fun k : ℕ => Real.log lam31 / 4 +
        (1/4 : ℝ) * (((1 : ℝ)/(k:ℝ)) *
          Real.log ((a0001 k : ℝ) / lam31^k))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hkpos : (0:ℝ) < (k:ℝ) := by exact_mod_cast hk
    have hkne : (k:ℝ) ≠ 0 := ne_of_gt hkpos
    have hlamne : lam31^k ≠ 0 := pow_ne_zero k (ne_of_gt lam31_pos)
    have hratio_ne : (a0001 k : ℝ) / lam31^k ≠ 0 :=
      div_ne_zero (ne_of_gt (a0001_pos k)) hlamne
    have hlogeq : Real.log (a0001 k : ℝ) =
        Real.log (lam31^k) + Real.log ((a0001 k : ℝ) / lam31^k) := by
      have hdecomp : (a0001 k : ℝ) = lam31^k * ((a0001 k : ℝ) / lam31^k) := by
        field_simp [hlamne]
      conv_lhs => rw [hdecomp]
      rw [Real.log_mul hlamne hratio_ne]
    rw [hlogeq, Real.log_pow]
    field_simp [hkne]
  exact hlim.congr' heq.symm

/-- Exact base-2 entropy limit: tends to (1/4) log2((3+sqrt13)/2). -/
theorem a0001_entropy_tendsto :
    Tendsto (fun k : ℕ => Real.logb 2 (a0001 k : ℝ) / (4 * (k : ℝ))) atTop
      (nhds (Real.logb 2 lam31 / 4)) := by
  have hlog2ne : Real.log 2 ≠ 0 := by
    exact ne_of_gt (Real.log_pos (by norm_num))
  have hscale : Tendsto (fun k : ℕ => (1 / Real.log 2) *
      (Real.log (a0001 k : ℝ) / (4 * (k : ℝ)))) atTop
      (nhds ((1 / Real.log 2) * (Real.log lam31 / 4))) := by
    exact (tendsto_const_nhds (x := (1 / Real.log 2))).mul a0001_log_tendsto
  have hEq : (fun k : ℕ => Real.logb 2 (a0001 k : ℝ) / (4 * (k : ℝ)))
      =ᶠ[atTop] (fun k : ℕ => (1 / Real.log 2) *
        (Real.log (a0001 k : ℝ) / (4 * (k : ℝ)))) := by
    filter_upwards with k
    unfold Real.logb
    ring
  have hval : (1 / Real.log 2) * (Real.log lam31 / 4) =
      Real.logb 2 lam31 / 4 := by
    unfold Real.logb
    ring
  rw [← hval]
  exact hscale.congr' hEq.symm

#print axioms M1Q_mulVec
#print axioms MbQ_mulVec
#print axioms boundA
#print axioms boundB
#print axioms boundC
#print axioms boundD
#print axioms matrix_bound
#print axioms MbQ_nonneg
#print axioms mulVec_le_mulVec
#print axioms product_bound
#print axioms tail_bound
#print axioms forward_row_bound_fails
#print axioms M31_sq
#print axioms M31_pow_rec
#print axioms a0001_rec
#print axioms a0001_0
#print axioms a0001_1
#print axioms a0001_2
#print axioms a0001_3
#print axioms a0001_4
#print axioms a0001_5
#print axioms a0001_6
#print axioms a0001_7
#print axioms lam31_quad
#print axioms r_fourth_gt_lam31

#print axioms a0001_eq_closed
#print axioms a0001_ratio_tendsto
#print axioms a0001_log_tendsto
#print axioms a0001_entropy_tendsto

/- Coordinator-added axiom audit for helper declarations. -/
#print axioms sqrt13_sq
#print axioms sqrt13_pos
#print axioms lam31_pos
#print axioms mu31_lt_lam31
#print axioms neg_mu31_lt_lam31
#print axioms abs_mu31_lt_lam31
#print axioms mu31_quad
#print axioms alpha_add_beta
#print axioms alpha_mul_lam_add
#print axioms closed0001_rec
#print axioms closed0001_zero
#print axioms closed0001_one
#print axioms closed0001_pos
#print axioms a0001_cast_rec
#print axioms a0001_pos
#print axioms closed0001_div_pow
#print axioms ratio_abs_lt_one
#print axioms alpha31_pos
#print axioms a0001_log_ratio_tendsto
#print axioms block_prod_nonneg
#print axioms uniform_block_tail_bound
