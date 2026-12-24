import Mathlib

open Matrix

/- A tighter rational super-eigenvector bound for the same Claim 3 matrices.
The induction thresholds are unchanged; only the positive rational base is
reduced from 339/250 to 88/65. -/
namespace TightBound

def rTightQ : ℚ := 88 / 65

def vQ : Fin 2 → ℚ := ![50, 37]

def M1Q (w : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![1, (w : ℚ); 1, (w : ℚ) - 1]

def MbQ (w b : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  if b = 1 then M1Q w else !![((w : ℚ) + 1), 0; (w : ℚ), 0]

lemma boundAT (w : ℕ) (hw : 1 ≤ w) :
    37 * (w : ℚ) + 50 ≤ 50 * rTightQ ^ (w + 1) := by
  let P : ℕ → Prop := fun n => 37 * (n : ℚ) + 50 ≤ 50 * rTightQ ^ (n + 1)
  have hbase2 : P 2 := by norm_num [P, rTightQ]
  have hstep : ∀ n, 2 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 50 * rTightQ ^ (n + 1)
    have hX : 37 * (n : ℚ) + 50 ≤ X := h
    have hfac : 37 ≤ (rTightQ - 1) * (37 * (n : ℚ) + 50) := by
      have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rTightQ - 1 = 23 / 65 := by norm_num [rTightQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rTightQ - 1 := by norm_num [rTightQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : 37 ≤ (rTightQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rTightQ]) _)
    have hstepX : X + 37 ≤ rTightQ * X := by nlinarith
    calc
      37 * ((n + 1 : ℕ) : ℚ) + 50 = (37 * (n : ℚ) + 50) + 37 := by
        push_cast; ring
      _ ≤ X + 37 := by linarith
      _ ≤ rTightQ * X := hstepX
      _ = 50 * rTightQ ^ (n + 1 + 1) := by
        dsimp [X]
        rw [pow_succ]
        ring
  by_cases h1 : w = 1
  · subst w
    norm_num [P, rTightQ]
  · have hw2 : 2 ≤ w := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase2
      (fun n hn ih => hstep n hn ih) w hw2

lemma boundBT (w : ℕ) (hw : 1 ≤ w) :
    37 * (w : ℚ) + 13 ≤ 37 * rTightQ ^ (w + 1) := by
  let P : ℕ → Prop := fun n => 37 * (n : ℚ) + 13 ≤ 37 * rTightQ ^ (n + 1)
  have hbase3 : P 3 := by norm_num [P, rTightQ]
  have hstep : ∀ n, 3 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 37 * rTightQ ^ (n + 1)
    have hX : 37 * (n : ℚ) + 13 ≤ X := h
    have hfac : 37 ≤ (rTightQ - 1) * (37 * (n : ℚ) + 13) := by
      have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rTightQ - 1 = 23 / 65 := by norm_num [rTightQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rTightQ - 1 := by norm_num [rTightQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : 37 ≤ (rTightQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rTightQ]) _)
    have hstepX : X + 37 ≤ rTightQ * X := by nlinarith
    calc
      37 * ((n + 1 : ℕ) : ℚ) + 13 = (37 * (n : ℚ) + 13) + 37 := by
        push_cast; ring
      _ ≤ X + 37 := by linarith
      _ ≤ rTightQ * X := hstepX
      _ = 37 * rTightQ ^ (n + 1 + 1) := by
        dsimp [X]
        rw [pow_succ]
        ring
  rcases w with _ | _ | _ | w
  · omega
  · norm_num [P, rTightQ]
  · norm_num [P, rTightQ]
  · have hw3 : 3 ≤ w + 3 := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase3
      (fun n hn ih => hstep n hn ih) (w + 3) hw3

lemma boundCT (w : ℕ) (hw : 1 ≤ w) :
    (w : ℚ) + 1 ≤ rTightQ ^ (w + 2) := by
  let P : ℕ → Prop := fun n => (n : ℚ) + 1 ≤ rTightQ ^ (n + 2)
  have hbase2 : P 2 := by norm_num [P, rTightQ]
  have hstep : ∀ n, 2 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := rTightQ ^ (n + 2)
    have hX : (n : ℚ) + 1 ≤ X := h
    have hfac : (1 : ℚ) ≤ (rTightQ - 1) * ((n : ℚ) + 1) := by
      have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rTightQ - 1 = 23 / 65 := by norm_num [rTightQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rTightQ - 1 := by norm_num [rTightQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : (1 : ℚ) ≤ (rTightQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact pow_nonneg (by norm_num [rTightQ]) _
    have hstepX : X + 1 ≤ rTightQ * X := by nlinarith
    calc
      ((n + 1 : ℕ) : ℚ) + 1 = ((n : ℚ) + 1) + 1 := by
        push_cast; ring
      _ ≤ X + 1 := by linarith
      _ ≤ rTightQ * X := hstepX
      _ = rTightQ ^ (n + 2 + 1) := by
        dsimp [X]
        exact (pow_succ' rTightQ (n + 2)).symm
      _ = rTightQ ^ (n + 1 + 2) := by congr 1
  by_cases h1 : w = 1
  · subst w
    norm_num [P, rTightQ]
  · have hw2 : 2 ≤ w := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase2
      (fun n hn ih => hstep n hn ih) w hw2

lemma boundDT (w : ℕ) (hw : 1 ≤ w) :
    50 * (w : ℚ) ≤ 37 * rTightQ ^ (w + 2) := by
  let P : ℕ → Prop := fun n => 50 * (n : ℚ) ≤ 37 * rTightQ ^ (n + 2)
  have hbase3 : P 3 := by norm_num [P, rTightQ]
  have hstep : ∀ n, 3 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 37 * rTightQ ^ (n + 2)
    have hX : 50 * (n : ℚ) ≤ X := h
    have hfac : (50 : ℚ) ≤ (rTightQ - 1) * (50 * (n : ℚ)) := by
      have hnq : (3 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rTightQ - 1 = 23 / 65 := by norm_num [rTightQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rTightQ - 1 := by norm_num [rTightQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : (50 : ℚ) ≤ (rTightQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rTightQ]) _)
    have hstepX : X + 50 ≤ rTightQ * X := by nlinarith
    calc
      50 * ((n + 1 : ℕ) : ℚ) = 50 * (n : ℚ) + 50 := by
        push_cast; ring
      _ ≤ X + 50 := by linarith
      _ ≤ rTightQ * X := hstepX
      _ = 37 * rTightQ ^ (n + 2 + 1) := by
        dsimp [X]
        conv_rhs => rw [pow_succ']
        ring
      _ = 37 * rTightQ ^ (n + 1 + 2) := by congr 1
  rcases w with _ | _ | _ | w
  · omega
  · norm_num [P, rTightQ]
  · norm_num [P, rTightQ]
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


theorem matrix_bound_tight (w b : ℕ) (hw : 1 ≤ w) (hb : 1 ≤ b) :
    ∀ i : Fin 2, (MbQ w b *ᵥ vQ) i ≤ rTightQ ^ (w + b) * vQ i := by
  intro i
  by_cases hb1 : b = 1
  · subst b
    have hmat : MbQ w 1 *ᵥ vQ = ![37 * (w : ℚ) + 50, 37 * (w : ℚ) + 13] := by
      simpa [MbQ] using M1Q_mulVec w
    rw [hmat]
    fin_cases i
    · simp [vQ]
      simpa [vQ, mul_comm] using boundAT w hw
    · simp [vQ]
      simpa [vQ, mul_comm] using boundBT w hw
  · have hb2 : 2 ≤ b := by omega
    rw [MbQ_mulVec w b hb1]
    have hpow1 : rTightQ ^ (w + 2) ≤ rTightQ ^ (w + b) := by
      apply pow_le_pow_right₀
      · norm_num [rTightQ]
      · omega
    have hC := boundCT w hw
    have hD := boundDT w hw
    fin_cases i
    · simp [vQ]
      have h1 : 50 * ((w : ℚ) + 1) ≤ 50 * rTightQ ^ (w + 2) := by linarith
      have h2 : 50 * rTightQ ^ (w + 2) ≤ 50 * rTightQ ^ (w + b) := by nlinarith
      linarith
    · simp [vQ]
      have h1 : 50 * (w : ℚ) ≤ 37 * rTightQ ^ (w + 2) := hD
      have h2 : 37 * rTightQ ^ (w + 2) ≤ 37 * rTightQ ^ (w + b) := by nlinarith
      linarith


lemma tight_lt_claimed : rTightQ < (339 : ℚ) / 250 := by
  norm_num [rTightQ]

lemma MbQ_nonneg_tight (w b : ℕ) (hw : 1 ≤ w) : ∀ i j : Fin 2, 0 ≤ MbQ w b i j := by
  intro i j
  by_cases hb1 : b = 1
  · subst b
    fin_cases i <;> fin_cases j <;> simp [M1Q, MbQ]
    · have : (0 : ℚ) ≤ (w : ℚ) := by positivity
      linarith
  · simp [MbQ, hb1]
    fin_cases i <;> fin_cases j <;> (simp [MbQ, hb1]; try positivity)

lemma mulVec_le_mulVec_tight {A : Matrix (Fin 2) (Fin 2) ℚ}
    (hA : ∀ i j, 0 ≤ A i j) {x y : Fin 2 → ℚ} (hxy : ∀ j, x j ≤ y j) :
    ∀ i, (A *ᵥ x) i ≤ (A *ᵥ y) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (hxy j) (hA i j)

/-- Product bound: every block transition product applied to v grows by r^(total length). -/
theorem product_bound_tight (blocks : List (ℕ × ℕ))
    (hblocks : ∀ p ∈ blocks, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    ∀ i : Fin 2,
      (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ vQ) i ≤
        rTightQ ^ ((blocks.map (fun p => p.1 + p.2)).sum) * vQ i := by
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
      have hA0 : ∀ i j, 0 ≤ MbQ p.1 p.2 i j := MbQ_nonneg_tight p.1 p.2 hp.1
      intro i
      rw [← Matrix.mulVec_mulVec vQ (MbQ p.1 p.2)
        ((rest.map (fun q => MbQ q.1 q.2)).prod)]
      have h2 : (MbQ p.1 p.2 *ᵥ
          (((rest.map (fun q => MbQ q.1 q.2)).prod) *ᵥ vQ)) i ≤
          (MbQ p.1 p.2 *ᵥ
            (rTightQ ^ ((rest.map (fun q => q.1 + q.2)).sum) • vQ)) i := by
        apply mulVec_le_mulVec_tight hA0
        intro j
        simpa [Pi.smul_apply, smul_eq_mul] using ih' j
      have h2' : (MbQ p.1 p.2 *ᵥ
          (((rest.map (fun q => MbQ q.1 q.2)).prod) *ᵥ vQ)) i ≤
          (rTightQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
            (MbQ p.1 p.2 *ᵥ vQ)) i := by
        simpa [Matrix.mulVec_smul] using h2
      have h3 : (rTightQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
          (MbQ p.1 p.2 *ᵥ vQ)) i ≤
          (rTightQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
            (rTightQ ^ (p.1 + p.2) • vQ)) i := by
        apply mul_le_mul_of_nonneg_left _
          (pow_nonneg (by norm_num [rTightQ]) _)
        exact matrix_bound_tight p.1 p.2 hp.1 hp.2 i
      have h4 : (rTightQ ^ ((rest.map (fun q => q.1 + q.2)).sum) •
          (rTightQ ^ (p.1 + p.2) • vQ)) i =
          rTightQ ^ (p.1 + p.2 + (rest.map (fun q => q.1 + q.2)).sum) * vQ i := by
        simp [Pi.smul_apply, smul_eq_mul, pow_add]
        ring
      exact le_trans h2' (le_trans h3 (le_of_eq h4))

/-- Partial zero-run or terminal block tail bound: T+1 <= 2 r^T. -/
lemma tail_bound_tight (T : ℕ) : (T : ℚ) + 1 ≤ 2 * rTightQ ^ T := by
  let P : ℕ → Prop := fun n => (n : ℚ) + 1 ≤ 2 * rTightQ ^ n
  have hbase2 : P 2 := by norm_num [P, rTightQ]
  have hstep : ∀ n, 2 ≤ n → P n → P (n + 1) := by
    intro n hn h
    let X : ℚ := 2 * rTightQ ^ n
    have hX : (n : ℚ) + 1 ≤ X := h
    have hfac : (1 : ℚ) ≤ (rTightQ - 1) * ((n : ℚ) + 1) := by
      have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
      have hr : rTightQ - 1 = 23 / 65 := by norm_num [rTightQ]
      rw [hr]
      nlinarith
    have hpos : 0 ≤ rTightQ - 1 := by norm_num [rTightQ]
    have hmul := mul_le_mul_of_nonneg_left hX hpos
    have hfacX : (1 : ℚ) ≤ (rTightQ - 1) * X := le_trans hfac hmul
    have hXnonneg : 0 ≤ X := by
      dsimp [X]
      exact mul_nonneg (by norm_num) (pow_nonneg (by norm_num [rTightQ]) _)
    have hstepX : X + 1 ≤ rTightQ * X := by nlinarith
    calc
      ((n + 1 : ℕ) : ℚ) + 1 = ((n : ℚ) + 1) + 1 := by
        push_cast; ring
      _ ≤ X + 1 := by linarith
      _ ≤ rTightQ * X := hstepX
      _ = 2 * rTightQ ^ (n + 1) := by
        dsimp [X]
        rw [pow_succ]
        ring
  have h01 : ∀ n, n ≤ 1 → P n := by
    intro n hn
    interval_cases n <;> norm_num [P, rTightQ]
  by_cases hw : T ≤ 1
  · exact h01 T hw
  · have h2 : 2 ≤ T := by omega
    exact Nat.le_induction (motive := fun n _ => P n) hbase2
      (fun n hn ih => hstep n hn ih) T h2

/-- The product of the nonnegative block matrices is nonnegative. -/
lemma block_prod_nonneg_tight (blocks : List (ℕ × ℕ))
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
      exact mul_nonneg (MbQ_nonneg_tight p.1 p.2 hp.1 i k) (ih hrest k j)

/-- Generic all-block/partial-tail accounting with the free initial state.
If `q` bounds the numbers of completions of a partial final segment of length
`T`, then the first-component suffix count is at most `(100/37) r^(S+T)`.
This is the uniform constant used for every center sequence after its block
decomposition; actual Rule-30-compatible words form a subset. -/
theorem uniform_block_tail_bound_tight (blocks : List (ℕ × ℕ)) (T : ℕ) (q : Fin 2 → ℚ)
    (hblocks : ∀ p ∈ blocks, 1 ≤ p.1 ∧ 1 ≤ p.2)
    (hq : ∀ i, q i ≤ (T : ℚ) + 1) :
    (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ q) 0 ≤
      (100 / 37 : ℚ) * rTightQ ^ ((blocks.map (fun p => p.1 + p.2)).sum + T) := by
  have hT : (0 : ℚ) ≤ rTightQ ^ T := pow_nonneg (by norm_num [rTightQ]) _
  have hq' : ∀ j, q j ≤ ((2 * rTightQ ^ T) / 37) • vQ j := by
    intro j
    have hqj : q j ≤ 2 * rTightQ ^ T := le_trans (hq j) (tail_bound_tight T)
    fin_cases j
    · simp [vQ]
      calc
        q 0 ≤ 2 * rTightQ ^ T := hqj
        _ ≤ (2 * rTightQ ^ T) / 37 * 50 := by nlinarith [hT]
    · simp [vQ]
      convert hqj using 1 <;> ring_nf <;> simp
  have hprod0 : (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ q) 0 ≤
      (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
        ((2 * rTightQ ^ T) / 37) • vQ) 0 := by
    exact (mulVec_le_mulVec_tight (block_prod_nonneg_tight blocks hblocks) hq') 0
  have hscale : (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
        ((2 * rTightQ ^ T) / 37) • vQ) 0 =
      ((2 * rTightQ ^ T) / 37) *
        (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ vQ) 0 := by
    simp [Matrix.mulVec_smul]
  have hbound := product_bound_tight blocks hblocks 0
  calc
    (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ q) 0
        ≤ (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ
          ((2 * rTightQ ^ T) / 37) • vQ) 0 := hprod0
    _ = ((2 * rTightQ ^ T) / 37) *
        (((blocks.map (fun p => MbQ p.1 p.2)).prod) *ᵥ vQ) 0 := hscale
    _ ≤ ((2 * rTightQ ^ T) / 37) *
        (rTightQ ^ ((blocks.map (fun p => p.1 + p.2)).sum) * 50) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [vQ] using hbound
    _ = (100 / 37 : ℚ) * rTightQ ^
        ((blocks.map (fun p => p.1 + p.2)).sum + T) := by
      rw [pow_add]
      ring



end TightBound

#print axioms TightBound.boundAT
#print axioms TightBound.boundBT
#print axioms TightBound.boundCT
#print axioms TightBound.boundDT
#print axioms TightBound.M1Q_mulVec
#print axioms TightBound.MbQ_mulVec
#print axioms TightBound.matrix_bound_tight
#print axioms TightBound.tight_lt_claimed

#print axioms TightBound.MbQ_nonneg_tight
#print axioms TightBound.mulVec_le_mulVec_tight
#print axioms TightBound.product_bound_tight
#print axioms TightBound.tail_bound_tight
#print axioms TightBound.block_prod_nonneg_tight
#print axioms TightBound.uniform_block_tail_bound_tight
