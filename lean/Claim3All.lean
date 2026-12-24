import Mathlib

open scoped Matrix BigOperators

/-- The claimed rational per-tick factor. -/
def q : ℚ := 339 / 250

lemma q_nonneg : 0 ≤ q := by norm_num [q]
lemma one_le_q : 1 ≤ q := by norm_num [q]

/-- First component for a white run followed by one black cell. -/
lemma white_left (w : ℕ) (hw : 1 ≤ w) :
    (37 * (w : ℚ) + 50) / 50 ≤ q ^ (w + 1) := by
  rcases (show w = 1 ∨ 2 ≤ w by omega) with rfl | hw
  · norm_num [q]
  induction w, hw using Nat.le_induction with
  | base => norm_num [q]
  | succ n hn ih =>
      have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      calc
        (37 * ((n + 1 : ℕ) : ℚ) + 50) / 50
            ≤ q * ((37 * (n : ℚ) + 50) / 50) := by
              push_cast
              norm_num [q]
              nlinarith
        _ ≤ q * q ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) q_nonneg
        _ = q ^ (n + 1 + 1) := by ring

/-- Second component for a white run followed by one black cell. -/
lemma white_right (w : ℕ) (hw : 1 ≤ w) :
    (37 * (w : ℚ) + 13) / 37 ≤ q ^ (w + 1) := by
  rcases (show w = 1 ∨ w = 2 ∨ 3 ≤ w by omega) with rfl | rfl | hw
  · norm_num [q]
  · norm_num [q]
  induction w, hw using Nat.le_induction with
  | base => norm_num [q]
  | succ n hn ih =>
      have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      calc
        (37 * ((n + 1 : ℕ) : ℚ) + 13) / 37
            ≤ q * ((37 * (n : ℚ) + 13) / 37) := by
              push_cast
              norm_num [q]
              nlinarith
        _ ≤ q * q ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) q_nonneg
        _ = q ^ (n + 1 + 1) := by ring

/-- The common bound needed for black runs of length at least two. -/
lemma black_left (w : ℕ) (hw : 1 ≤ w) :
    (w : ℚ) + 1 ≤ q ^ (w + 2) := by
  rcases (show w = 1 ∨ 2 ≤ w by omega) with rfl | hw
  · norm_num [q]
  induction w, hw using Nat.le_induction with
  | base => norm_num [q]
  | succ n hn ih =>
      have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      calc
        ((n + 1 : ℕ) : ℚ) + 1 ≤ q * ((n : ℚ) + 1) := by
          push_cast
          norm_num [q]
          nlinarith
        _ ≤ q * q ^ (n + 2) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) q_nonneg
        _ = q ^ (n + 1 + 2) := by ring

#print axioms white_left
#print axioms white_right
#print axioms black_left

/-- Second component for black runs of length at least two. -/
lemma black_right (w : ℕ) (hw : 1 ≤ w) :
    (50 * (w : ℚ)) / 37 ≤ q ^ (w + 2) := by
  rcases (show w = 1 ∨ w = 2 ∨ 3 ≤ w by omega) with rfl | rfl | hw
  · norm_num [q]
  · norm_num [q]
  induction w, hw using Nat.le_induction with
  | base => norm_num [q]
  | succ n hn ih =>
      have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      calc
        (50 * ((n + 1 : ℕ) : ℚ)) / 37
            ≤ q * ((50 * (n : ℚ)) / 37) := by
              push_cast
              norm_num [q]
              nlinarith
        _ ≤ q * q ^ (n + 2) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) q_nonneg
        _ = q ^ (n + 1 + 2) := by ring

#print axioms black_right

/-- The two-component initial vector, written as a column vector. -/
def initialVec : Fin 2 → ℚ := ![50, 37]

/-- `blockMatrix w 1` is `M_{w,1}`; for `b ≥ 2`, `blockMatrix w b`
is the stated matrix `M_{w,b}` (which is independent of `b`). -/
def blockMatrix (w b : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  if b = 1 then
    !![1, (w : ℚ); 1, (w : ℚ) - 1]
  else
    !![(w : ℚ) + 1, 0; (w : ℚ), 0]

lemma blockMatrix_apply_white (w : ℕ) (i : Fin 2) :
    (blockMatrix w 1 *ᵥ initialVec) i =
      ![(37 * (w : ℚ) + 50), (37 * (w : ℚ) + 13)] i := by
  fin_cases i <;>
    simp [blockMatrix, initialVec, Matrix.mulVec, Fin.sum_univ_two] <;> ring

lemma blockMatrix_apply_black (w b : ℕ) (hb : 2 ≤ b) (i : Fin 2) :
    (blockMatrix w b *ᵥ initialVec) i =
      ![50 * ((w : ℚ) + 1), 50 * (w : ℚ)] i := by
  have hb1 : b ≠ 1 := by omega
  fin_cases i <;>
    simp [blockMatrix, hb1, initialVec, Matrix.mulVec, Fin.sum_univ_two] <;> ring

/-- Exact componentwise form of the claimed one-block inequality. -/
theorem block_bound (w b : ℕ) (hw : 1 ≤ w) (hb : 1 ≤ b) (i : Fin 2) :
    (blockMatrix w b *ᵥ initialVec) i ≤
      q ^ (w + b) * initialVec i := by
  rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl | hb
  · rw [blockMatrix_apply_white]
    fin_cases i
    · change 37 * (w : ℚ) + 50 ≤ q ^ (w + 1) * 50
      nlinarith [white_left w hw]
    · change 37 * (w : ℚ) + 13 ≤ q ^ (w + 1) * 37
      nlinarith [white_right w hw]
  · rw [blockMatrix_apply_black w b hb]
    have hp : q ^ (w + 2) ≤ q ^ (w + b) :=
      pow_le_pow_right₀ one_le_q (by omega)
    fin_cases i
    · change 50 * ((w : ℚ) + 1) ≤ q ^ (w + b) * 50
      nlinarith [(black_left w hw).trans hp]
    · change 50 * (w : ℚ) ≤ q ^ (w + b) * 37
      nlinarith [(black_right w hw).trans hp]

#print axioms blockMatrix_apply_white
#print axioms blockMatrix_apply_black
#print axioms block_bound

lemma blockMatrix_nonneg (w b : ℕ) (hw : 1 ≤ w) (i j : Fin 2) :
    0 ≤ blockMatrix w b i j := by
  have hwq : (1 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  by_cases hb : b = 1
  · fin_cases i <;> fin_cases j <;> simp [blockMatrix, hb] <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [blockMatrix, hb] <;> positivity

lemma mulVec_mono_of_nonneg {M : Matrix (Fin 2) (Fin 2) ℚ}
    (hM : ∀ i j, 0 ≤ M i j) {u v : Fin 2 → ℚ} (huv : ∀ j, u j ≤ v j)
    (i : Fin 2) : (M *ᵥ u) i ≤ (M *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (huv j) (hM i j)

/-- Matrices are multiplied from left to right in reverse block order:
the head of the list is the last matrix applied to the vector. -/
def blocksProduct : List (ℕ × ℕ) → Matrix (Fin 2) (Fin 2) ℚ
  | [] => 1
  | (w, b) :: ps => blockMatrix w b * blocksProduct ps

def blocksLength : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (w, b) :: ps => w + b + blocksLength ps

/-- The one-block bounds telescope, provided that the list really is the
complete block decomposition and every block satisfies the hypotheses. -/
theorem blocks_bound (ps : List (ℕ × ℕ))
    (hvalid : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) (i : Fin 2) :
    (blocksProduct ps *ᵥ initialVec) i ≤
      q ^ (blocksLength ps) * initialVec i := by
  induction ps generalizing i with
  | nil => simp [blocksProduct, blocksLength]
  | cons p ps ih =>
      rcases p with ⟨w, b⟩
      have hp : 1 ≤ w ∧ 1 ≤ b := hvalid (w, b) (by simp)
      have hps : ∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2 := by
        intro p hp
        exact hvalid p (by simp [hp])
      have hmono := mulVec_mono_of_nonneg
        (blockMatrix_nonneg w b hp.1) (fun j => ih hps j) i
      simp only [blocksProduct, blocksLength]
      rw [← Matrix.mulVec_mulVec]
      calc
        (blockMatrix w b *ᵥ blocksProduct ps *ᵥ initialVec) i
            ≤ (blockMatrix w b *ᵥ
                (fun j => q ^ blocksLength ps * initialVec j)) i := hmono
        _ = q ^ blocksLength ps *
              (blockMatrix w b *ᵥ initialVec) i := by
              simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
              ring
        _ ≤ q ^ blocksLength ps *
              (q ^ (w + b) * initialVec i) := by
              exact mul_le_mul_of_nonneg_left
                (block_bound w b hp.1 hp.2 i) (pow_nonneg q_nonneg _)
        _ = q ^ (w + b + blocksLength ps) * initialVec i := by
              rw [pow_add]
              ring

/-- If `M` instead means the displayed two-matrix product with only one
`w+b` exponent, the claim is already false at `w=1, b=2`. -/
theorem ambiguous_product_counterexample :
    ¬ ((blockMatrix 1 2 *ᵥ (blockMatrix 1 1 *ᵥ initialVec)) 0 ≤
      q ^ (1 + 2) * initialVec 0) := by
  have hinner : blockMatrix 1 1 *ᵥ initialVec = ![87, 50] := by
    funext i
    rw [blockMatrix_apply_white]
    fin_cases i <;> norm_num
  rw [hinner]
  norm_num [blockMatrix, initialVec, Matrix.mulVec, Fin.sum_univ_two, q]

#print axioms blockMatrix_nonneg
#print axioms mulVec_mono_of_nonneg
#print axioms blocks_bound
#print axioms ambiguous_product_counterexample

#print axioms q_nonneg
#print axioms one_le_q

noncomputable section

/-- The least possible uniform factor for the displayed one-block bounds
at the fixed initial vector `[50,37]`. -/
def qstar : ℝ := (62 / 25 : ℝ) ^ ((3 : ℝ)⁻¹)

lemma qstar_nonneg : 0 ≤ qstar := by
  dsimp [qstar]
  positivity

lemma qstar_pos : 0 < qstar := by
  dsimp [qstar]
  positivity

lemma qstar_cubed : qstar ^ 3 = (62 / 25 : ℝ) := by
  exact Real.rpow_inv_natCast_pow (by norm_num) (by norm_num)

lemma qstar_lower : (1353 / 1000 : ℝ) < qstar := by
  apply lt_of_pow_lt_pow_left₀ 3 qstar_nonneg
  rw [qstar_cubed]
  norm_num

lemma qstar_upper : qstar < (339 / 250 : ℝ) := by
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num : (0 : ℝ) ≤ 339 / 250)
  rw [qstar_cubed]
  norm_num

lemma four_thirds_lt_qstar : (4 / 3 : ℝ) < qstar := by
  apply lt_of_pow_lt_pow_left₀ 3 qstar_nonneg
  rw [qstar_cubed]
  norm_num

lemma qstar_sq_lower : (87 / 50 : ℝ) < qstar ^ 2 := by
  have h := pow_lt_pow_left₀ qstar_lower (by norm_num : (0 : ℝ) ≤ 1353 / 1000)
    (by norm_num : 2 ≠ 0)
  norm_num at h ⊢
  linarith

lemma qstar_fourth_lower : (124 / 37 : ℝ) < qstar ^ 4 := by
  have heq : qstar ^ 4 = qstar * qstar ^ 3 := by ring
  rw [heq]
  calc
    (124 / 37 : ℝ) < (1353 / 1000 : ℝ) * (62 / 25) := by norm_num
    _ < qstar * (62 / 25) :=
      mul_lt_mul_of_pos_right qstar_lower (by norm_num)
    _ = qstar * qstar ^ 3 := by rw [qstar_cubed]

lemma qstar_fifth_lower : (150 / 37 : ℝ) < qstar ^ 5 := by
  have heq : qstar ^ 5 = qstar ^ 2 * qstar ^ 3 := by ring
  rw [heq]
  calc
    (150 / 37 : ℝ) < (87 / 50 : ℝ) * (62 / 25) := by norm_num
    _ < qstar ^ 2 * (62 / 25) :=
      mul_lt_mul_of_pos_right qstar_sq_lower (by norm_num)
    _ = qstar ^ 2 * qstar ^ 3 := by rw [qstar_cubed]

/-- No smaller nonnegative factor can satisfy all the one-block claims. -/
lemma qstar_necessary {r : ℝ} (hr : 0 ≤ r)
    (h : (37 * (2 : ℝ) + 50) / 50 ≤ r ^ (2 + 1)) : qstar ≤ r := by
  apply le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hr
  rw [qstar_cubed]
  norm_num at h ⊢
  exact h

#print axioms qstar_nonneg
#print axioms qstar_pos
#print axioms qstar_cubed
#print axioms qstar_lower
#print axioms qstar_upper
#print axioms four_thirds_lt_qstar
#print axioms qstar_sq_lower
#print axioms qstar_fourth_lower
#print axioms qstar_fifth_lower
#print axioms qstar_necessary

lemma tight_white_left (w : ℕ) (hw : 1 ≤ w) :
    (37 * (w : ℝ) + 50) / 50 ≤ qstar ^ (w + 1) := by
  rcases (show w = 1 ∨ 2 ≤ w by omega) with rfl | hw
  · have h := qstar_sq_lower.le
    norm_num at h ⊢
    linarith
  induction w, hw using Nat.le_induction with
  | base =>
      rw [show 2 + 1 = 3 by omega, qstar_cubed]
      norm_num
  | succ n hn ih =>
      have hnq : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right four_thirds_lt_qstar.le
        (show (0 : ℝ) ≤ 37 * (n : ℝ) + 50 by positivity)
      calc
        (37 * ((n + 1 : ℕ) : ℝ) + 50) / 50
            ≤ qstar * ((37 * (n : ℝ) + 50) / 50) := by
              push_cast
              nlinarith
        _ ≤ qstar * qstar ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) qstar_nonneg
        _ = qstar ^ (n + 1 + 1) := by ring

lemma tight_white_right (w : ℕ) (hw : 1 ≤ w) :
    (37 * (w : ℝ) + 13) / 37 ≤ qstar ^ (w + 1) := by
  rcases (show w = 1 ∨ w = 2 ∨ 3 ≤ w by omega) with rfl | rfl | hw
  · have h := qstar_sq_lower.le
    norm_num at h ⊢
    linarith
  · rw [show 2 + 1 = 3 by omega, qstar_cubed]
    norm_num
  induction w, hw using Nat.le_induction with
  | base =>
      norm_num only [Nat.cast_ofNat, pow_succ, pow_zero]
      exact qstar_fourth_lower.le
  | succ n hn ih =>
      have hnq : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right four_thirds_lt_qstar.le
        (show (0 : ℝ) ≤ 37 * (n : ℝ) + 13 by positivity)
      calc
        (37 * ((n + 1 : ℕ) : ℝ) + 13) / 37
            ≤ qstar * ((37 * (n : ℝ) + 13) / 37) := by
              push_cast
              nlinarith
        _ ≤ qstar * qstar ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) qstar_nonneg
        _ = qstar ^ (n + 1 + 1) := by ring

lemma tight_black_left (w : ℕ) (hw : 1 ≤ w) :
    (w : ℝ) + 1 ≤ qstar ^ (w + 2) := by
  rcases (show w = 1 ∨ 2 ≤ w by omega) with rfl | hw
  · rw [show 1 + 2 = 3 by omega, qstar_cubed]
    norm_num
  induction w, hw using Nat.le_induction with
  | base =>
      have h := qstar_fourth_lower.le
      norm_num at h ⊢
      linarith
  | succ n hn ih =>
      have hnq : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right four_thirds_lt_qstar.le
        (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
      calc
        ((n + 1 : ℕ) : ℝ) + 1 ≤ qstar * ((n : ℝ) + 1) := by
          push_cast
          nlinarith
        _ ≤ qstar * qstar ^ (n + 2) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) qstar_nonneg
        _ = qstar ^ (n + 1 + 2) := by ring

lemma tight_black_right (w : ℕ) (hw : 1 ≤ w) :
    (50 * (w : ℝ)) / 37 ≤ qstar ^ (w + 2) := by
  rcases (show w = 1 ∨ w = 2 ∨ 3 ≤ w by omega) with rfl | rfl | hw
  · rw [show 1 + 2 = 3 by omega, qstar_cubed]
    norm_num
  · have h := qstar_fourth_lower.le
    norm_num at h ⊢
    linarith
  induction w, hw using Nat.le_induction with
  | base =>
      have h := qstar_fifth_lower.le
      norm_num at h ⊢
      exact h
  | succ n hn ih =>
      have hnq : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hmul := mul_le_mul_of_nonneg_right four_thirds_lt_qstar.le
        (show (0 : ℝ) ≤ 50 * (n : ℝ) / 37 by positivity)
      calc
        (50 * ((n + 1 : ℕ) : ℝ)) / 37
            ≤ qstar * ((50 * (n : ℝ)) / 37) := by
              push_cast
              nlinarith
        _ ≤ qstar * qstar ^ (n + 2) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) qstar_nonneg
        _ = qstar ^ (n + 1 + 2) := by ring

#print axioms tight_white_left
#print axioms tight_white_right
#print axioms tight_black_left
#print axioms tight_black_right

/-- Rule 30 on Booleans. -/
def rule30 (l c r : Bool) : Bool := Bool.xor l (c || r)

/-- On a black center cell the east bit is irrelevant and `W1 = !c(next)`.
In particular black-to-black forces `W1=false` and black-to-white forces
`W1=true`, including at a leading black run. -/
theorem black_center_forces (w e next : Bool)
    (h : rule30 w true e = next) : w = !next := by
  cases w <;> cases e <;> cases next <;> simp [rule30] at h ⊢

/-- On a white center cell, `W1 = xor E1 c(next)`. -/
theorem white_center_forces (w e next : Bool)
    (h : rule30 w false e = next) : w = Bool.xor e next := by
  cases w <;> cases e <;> cases next <;> simp [rule30] at h ⊢

/-- The nearest east cell can only turn on during a white center run. -/
theorem east_turns_on (e1 e2 : Bool) : e1 ≤ rule30 false e1 e2 := by
  cases e1 <;> cases e2 <;> simp [rule30]

/-- Consequently E1 is nondecreasing throughout an infinite white tail. -/
theorem monotone_E1_of_white_tail (E1 E2 : ℕ → Bool)
    (h : ∀ t, E1 (t+1) = rule30 false (E1 t) (E2 t)) : Monotone E1 := by
  apply monotone_nat_of_le_succ
  intro t
  rw [h t]
  exact east_turns_on _ _

/-- In an all-white tail, W1 equals E1 and is therefore nondecreasing.
This is the required constant-tail repair; no block-matrix hypothesis is used. -/
theorem monotone_W1_of_white_tail (W1 E1 E2 : ℕ → Bool)
    (hcenter : ∀ t, rule30 (W1 t) false (E1 t) = false)
    (heast : ∀ t, E1 (t+1) = rule30 false (E1 t) (E2 t)) :
    (∀ t, W1 t = E1 t) ∧ Monotone W1 := by
  have hwe : ∀ t, W1 t = E1 t := by
    intro t
    simpa using white_center_forces (W1 t) (E1 t) false (hcenter t)
  refine ⟨hwe, ?_⟩
  intro a b hab
  rw [hwe a, hwe b]
  exact monotone_E1_of_white_tail E1 E2 heast hab

/-- In an all-black tail every W1 bit is forced to zero. -/
theorem W1_zero_of_black_tail (W1 E1 : ℕ → Bool)
    (hcenter : ∀ t, rule30 (W1 t) true (E1 t) = true) :
    ∀ t, W1 t = false := by
  intro t
  have h := black_center_forces (W1 t) (E1 t) true (hcenter t)
  simpa using h

#print axioms black_center_forces
#print axioms white_center_forces
#print axioms east_turns_on
#print axioms monotone_E1_of_white_tail
#print axioms monotone_W1_of_white_tail
#print axioms W1_zero_of_black_tail

noncomputable section

open scoped Matrix BigOperators

/-- The matrix associated to the period word `0001` (white length 3,
black length 1), over the reals. -/
def A0001 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; 1, 2]

def rho : ℝ := (3 + Real.sqrt 13) / 2
def sigma : ℝ := (3 - Real.sqrt 13) / 2

def plusVec : Fin 2 → ℝ := ![3, rho - 1]
def minusVec : Fin 2 → ℝ := ![3, sigma - 1]
def initial : Fin 2 → ℝ := ![50, 37]

lemma sqrt13_nonneg : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
lemma sqrt13_sq : (Real.sqrt 13) ^ 2 = 13 := by
  rw [Real.sq_sqrt]
  norm_num
lemma sqrt13_pos : 0 < Real.sqrt 13 := by
  have h : (3 : ℝ) < Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith
lemma three_lt_sqrt13 : (3 : ℝ) < Real.sqrt 13 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)
lemma sqrt13_lt_four : Real.sqrt 13 < (4 : ℝ) :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

lemma rho_sq : rho ^ 2 = 3 * rho + 1 := by
  dsimp [rho]
  nlinarith [sqrt13_sq]

lemma sigma_sq : sigma ^ 2 = 3 * sigma + 1 := by
  dsimp [sigma]
  nlinarith [sqrt13_sq]

lemma one_lt_rho : 1 < rho := by
  dsimp [rho]
  nlinarith [three_lt_sqrt13]

lemma abs_sigma_lt_one : |sigma| < 1 := by
  have h0 := sqrt13_nonneg
  have h3 := three_lt_sqrt13
  have h4 := sqrt13_lt_four
  rw [abs_lt]
  dsimp [sigma]
  constructor <;> linarith

lemma A0001_eigen_plus : A0001 *ᵥ plusVec = rho • plusVec := by
  funext i
  fin_cases i <;>
    simp [A0001, plusVec, Matrix.mulVec, Fin.sum_univ_two, rho] <;>
    nlinarith [sqrt13_sq]

lemma A0001_eigen_minus : A0001 *ᵥ minusVec = sigma • minusVec := by
  funext i
  fin_cases i <;>
    simp [A0001, minusVec, Matrix.mulVec, Fin.sum_univ_two, sigma] <;>
    nlinarith [sqrt13_sq]

/-- Positive eigenvector coefficients of the stated initial vector. -/
def plusCoeff : ℝ := (25 + 86 / Real.sqrt 13) / 3
def minusCoeff : ℝ := (25 - 86 / Real.sqrt 13) / 3

lemma sqrt13_ne : Real.sqrt 13 ≠ 0 := ne_of_gt sqrt13_pos

lemma plusCoeff_pos : 0 < plusCoeff := by
  dsimp [plusCoeff]
  positivity

lemma minusCoeff_pos : 0 < minusCoeff := by
  have hs : (7 : ℝ) / 2 < Real.sqrt 13 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h : 86 / Real.sqrt 13 < 25 := by
    apply (div_lt_iff₀ sqrt13_pos).2
    linarith
  dsimp [minusCoeff]
  linarith

lemma initial_decomposition :
    initial = plusCoeff • plusVec + minusCoeff • minusVec := by
  funext i
  fin_cases i
  · dsimp [initial, plusCoeff, minusCoeff, plusVec, minusVec]
    ring
  · dsimp [initial, plusCoeff, minusCoeff, plusVec, minusVec, rho, sigma]
    field_simp [sqrt13_ne]
    nlinarith [sqrt13_sq]

#print axioms rho_sq
#print axioms sigma_sq
#print axioms one_lt_rho
#print axioms abs_sigma_lt_one
#print axioms A0001_eigen_plus
#print axioms A0001_eigen_minus
#print axioms plusCoeff_pos
#print axioms minusCoeff_pos
#print axioms initial_decomposition

#print axioms sqrt13_nonneg
#print axioms sqrt13_sq
#print axioms sqrt13_pos
#print axioms three_lt_sqrt13
#print axioms sqrt13_lt_four
#print axioms sqrt13_ne
