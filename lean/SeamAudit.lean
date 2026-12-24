import Mathlib

set_option autoImplicit false

namespace SeamAudit

/-- Rule 30 local rule: `F(l,c,r) = l XOR (c OR r)`. -/
def rule30 (l c r : Bool) : Bool := Bool.xor l (c || r)

/-- The two center-seam identities at the cell `0` and cell `1` of the
bi-infinite Rule 30 orbit:
  c(t+1)  = W1(t) XOR (c(t) OR E1(t))
  E1(t+1) = c(t)  XOR (E1(t) OR E2(t)).
-/
def SeamEqs (c W1 E1 E2 : ℕ → Bool) : Prop :=
  (∀ t : ℕ, c (t + 1) = Bool.xor (W1 t) (c t || E1 t)) ∧
  (∀ t : ℕ, E1 (t + 1) = Bool.xor (c t) (E1 t || E2 t))

/-- On a time where the center is white, `E1` cannot decrease. -/
lemma E1_le_succ_of_white {c E1 E2 : ℕ → Bool}
    (hE : ∀ t : ℕ, E1 (t + 1) = Bool.xor (c t) (E1 t || E2 t))
    {t : ℕ} (hc : c t = false) :
    E1 t ≤ E1 (t + 1) := by
  rw [hE t, hc]
  cases E1 t <;> cases E2 t <;> decide

/-- On a white run of length `w`, `E1` is nondecreasing from `t` to `t+w`. -/
lemma E1_mono_on_white_run {c E1 E2 : ℕ → Bool}
    (hE : ∀ t : ℕ, E1 (t + 1) = Bool.xor (c t) (E1 t || E2 t))
    {t w : ℕ} (hc : ∀ i < w, c (t + i) = false) :
    ∀ i j : ℕ, i ≤ j → j ≤ w → E1 (t + i) ≤ E1 (t + j) := by
  intro i j hij hjw
  have hstep : ∀ k < w, E1 (t + k) ≤ E1 (t + k + 1) := by
    intro k hk
    have h := E1_le_succ_of_white hE (t := t + k) (by simpa using hc k hk)
    simpa [Nat.add_assoc] using h
  revert hjw
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ m him ih =>
      intro hmw
      exact le_trans (ih (by omega)) (hstep m (by omega))

/-- A white-to-white step of the center forces `W1 = E1`. -/
lemma W1_eq_E1_of_white_white {c W1 E1 : ℕ → Bool}
    (hC : ∀ t : ℕ, c (t + 1) = Bool.xor (W1 t) (c t || E1 t))
    {t : ℕ} (hc0 : c t = false) (hc1 : c (t + 1) = false) :
    W1 t = E1 t := by
  have h := hC t
  rw [hc0, hc1] at h
  simp only [Bool.false_or] at h
  cases h1 : W1 t <;> cases h2 : E1 t <;> simp [h1, h2] at h ⊢

/-- The last step of a white-to-black transition forces `¬W1 = E1`. -/
lemma not_W1_eq_E1_of_white_black {c W1 E1 : ℕ → Bool}
    (hC : ∀ t : ℕ, c (t + 1) = Bool.xor (W1 t) (c t || E1 t))
    {t : ℕ} (hc0 : c t = false) (hc1 : c (t + 1) = true) :
    (! W1 t) = E1 t := by
  have h := hC t
  rw [hc0, hc1] at h
  simp only [Bool.false_or] at h
  cases h1 : W1 t <;> cases h2 : E1 t <;> simp [h1, h2] at h ⊢

/-- Claim 1, seam part: on a white run `c(t)..c(t+w-1)=0`, `c(t+w)=1`,
the `W1` word satisfies the monotone chain
`W1(t) ≤ ... ≤ W1(t+w-2) ≤ ¬W1(t+w-1)`.
We state it without subtraction by using conditions `j+2 ≤ w`. -/
theorem white_run_W1_chain {c W1 E1 E2 : ℕ → Bool}
    (hC : ∀ t : ℕ, c (t + 1) = Bool.xor (W1 t) (c t || E1 t))
    (hE : ∀ t : ℕ, E1 (t + 1) = Bool.xor (c t) (E1 t || E2 t))
    {t w : ℕ} (hw : 1 ≤ w)
    (hc : ∀ i < w, c (t + i) = false)
    (hend : c (t + w) = true) :
    (∀ i j : ℕ, i ≤ j → j + 2 ≤ w → W1 (t + i) ≤ W1 (t + j)) ∧
    (∀ i : ℕ, i + 2 ≤ w → W1 (t + i) ≤ ! W1 (t + (w - 1))) := by
  constructor
  · intro i j hij hjw
    have hiw : i < w := by omega
    have hjw' : j < w := by omega
    have hiw1 : i + 1 < w := by omega
    have hjw1 : j + 1 < w := by omega
    have hwi : W1 (t + i) = E1 (t + i) := by
      apply W1_eq_E1_of_white_white hC
      · simpa using hc i hiw
      · simpa [Nat.add_assoc] using hc (i + 1) hiw1
    have hwj : W1 (t + j) = E1 (t + j) := by
      apply W1_eq_E1_of_white_white hC
      · simpa using hc j hjw'
      · simpa [Nat.add_assoc] using hc (j + 1) hjw1
    rw [hwi, hwj]
    exact E1_mono_on_white_run hE hc i j hij (by omega)
  · intro i hiw
    have hiw' : i < w := by omega
    have hiw1 : i + 1 < w := by omega
    have hwi : W1 (t + i) = E1 (t + i) := by
      apply W1_eq_E1_of_white_white hC
      · simpa using hc i hiw'
      · simpa [Nat.add_assoc] using hc (i + 1) hiw1
    have hend' : (! W1 (t + (w - 1))) = E1 (t + (w - 1)) := by
      have hcw1 : c (t + (w - 1)) = false := by
        have h := hc (w - 1) (by omega)
        simpa using h
      have hcw : c (t + (w - 1) + 1) = true := by
        have h : t + (w - 1) + 1 = t + w := by omega
        simpa [h] using hend
      exact not_W1_eq_E1_of_white_black hC hcw1 hcw
    rw [hwi, hend']
    exact E1_mono_on_white_run hE hc i (w - 1) (by omega) (by omega)

/-- The same chain, stated as a predicate on finite Boolean words. -/
def ChainOk (w : ℕ) (v : Fin w → Bool) : Prop :=
  (∀ i j : Fin w, i.val ≤ j.val → j.val + 2 ≤ w → v i ≤ v j) ∧
  (∀ i j : Fin w, i.val + 1 = j.val → j.val + 1 = w → v i ≤ ! v j)

/-- Claim 2, seam part, indexed at `s = tB - 1` so no natural-number
subtraction is needed.  If `c(s)=0, c(s+1)=1, c(s+2)=0` and `W1(s)=0`,
then `E1(s)=1, E1(s+1)=1, E1(s+2)=0` and `W1(s+2)=c(s+3)`.
We also record the extra forced bit `W1(s+1)=1`. -/
theorem claim2_switch {c W1 E1 E2 : ℕ → Bool}
    (hC : ∀ t : ℕ, c (t + 1) = Bool.xor (W1 t) (c t || E1 t))
    (hE : ∀ t : ℕ, E1 (t + 1) = Bool.xor (c t) (E1 t || E2 t))
    {s : ℕ}
    (hc0 : c s = false) (hc1 : c (s + 1) = true) (hc2 : c (s + 2) = false)
    (hw0 : W1 s = false) :
    E1 s = true ∧ E1 (s + 1) = true ∧ E1 (s + 2) = false ∧
      W1 (s + 2) = c (s + 3) ∧ W1 (s + 1) = true := by
  have e0 : E1 s = true := by
    have h := hC s
    rw [hc0, hc1, hw0] at h
    simpa using h.symm
  have e1 : E1 (s + 1) = true := by
    have h := hE s
    rw [hc0, e0] at h
    simpa using h
  have e2 : E1 (s + 2) = false := by
    have h := hE (s + 1)
    have h1 : s + 1 + 1 = s + 2 := by omega
    rw [h1] at h
    rw [hc1, e1] at h
    simpa using h
  have w2 : W1 (s + 2) = c (s + 3) := by
    have h := hC (s + 2)
    have h1 : s + 2 + 1 = s + 3 := by omega
    rw [h1] at h
    rw [hc2, e2] at h
    simpa using h.symm
  have w1 : W1 (s + 1) = true := by
    have h := hC (s + 1)
    have h1 : s + 1 + 1 = s + 2 := by omega
    rw [h1] at h
    rw [hc2] at h
    -- h : false = Bool.xor (W1 (s+1)) (c (s+1) || E1 (s+1))
    rw [hc1, e1] at h
    cases hw : W1 (s + 1) <;> simp [hw] at h ⊢
  exact ⟨e0, e1, e2, w2, w1⟩

lemma true_le_false_false : ¬ (true ≤ false) := by decide

instance chainOk_decidable (w : ℕ) : DecidablePred (ChainOk w) := by
  intro v
  unfold ChainOk
  infer_instance

/-- Candidate words: for `j < w-1`, ones on `[j, w-2]`, zero on the last bit;
for `j = w-1`, the all-zero word; for `j = w`, zero on the prefix and one on
the last bit.  There are at most `w+1` such candidate words. -/
def cand (w : ℕ) (j : Fin (w + 1)) (i : Fin w) : Bool :=
  if j.val + 1 < w then
    decide (j.val ≤ i.val) && decide (i.val + 1 < w)
  else if j.val = w then
    decide (i.val + 1 = w)
  else false

lemma exists_cand_of_chainOk (w : ℕ) (v : Fin w → Bool) (hv : ChainOk w v) :
    ∃ j : Fin (w + 1), cand w j = v := by
  classical
  by_cases hw0 : w = 0
  · subst w
    refine ⟨⟨0, by omega⟩, ?_⟩
    funext i
    exact Fin.elim0 i
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw0
    by_cases hpre : ∃ i : Fin w, i.val + 1 < w ∧ v i = true
    · let P : ℕ → Prop := fun n => ∃ hn : n < w, n + 1 < w ∧ v ⟨n, hn⟩ = true
      have hP : ∃ n, P n := by
        rcases hpre with ⟨i, hi, hvi⟩
        exact ⟨i.val, i.isLt, hi, by simpa using hvi⟩
      let k := Nat.find hP
      have hkspec : P k := Nat.find_spec hP
      rcases hkspec with ⟨hklt, hkpre, hkv⟩
      let j : Fin (w + 1) := ⟨k, by omega⟩
      refine ⟨j, ?_⟩
      funext i
      have hcand : cand w j i =
          (decide (k ≤ i.val) && decide (i.val + 1 < w)) := by
        simp [cand, j, hkpre]
      rw [hcand]
      by_cases hik : i.val < k
      · have hle : ¬ k ≤ i.val := by omega
        rw [decide_eq_false hle]
        simp only [Bool.false_and]
        cases hvi : v i
        · rfl
        · exfalso
          have hPi : P i.val := ⟨i.isLt, by omega, by simpa using hvi⟩
          exact Nat.find_min hP hik hPi
      · have hki : k ≤ i.val := by omega
        rw [decide_eq_true hki]
        by_cases hilast : i.val + 1 < w
        · rw [decide_eq_true hilast]
          simp only [Bool.and_true]
          have hmono := hv.1 ⟨k, hklt⟩ i (by omega) (by omega)
          rw [hkv] at hmono
          cases hvi : v i
          · exfalso
            rw [hvi] at hmono
            exact absurd hmono true_le_false_false
          · rfl
        · rw [decide_eq_false hilast]
          simp only [Bool.and_false]
          have hieq : i.val + 1 = w := by omega
          have hw2 : 2 ≤ w := by omega
          let im2 : Fin w := ⟨w - 2, by omega⟩
          have him2mono : v im2 = true := by
            have hmono := hv.1 ⟨k, hklt⟩ im2 (by simp [im2]; omega) (by simp [im2]; omega)
            rw [hkv] at hmono
            cases h' : v im2
            · exfalso
              rw [h'] at hmono
              exact absurd hmono true_le_false_false
            · rfl
          have him2_val : im2.val + 1 = i.val := by simp [im2]; omega
          have hsecond := hv.2 im2 i him2_val hieq
          rw [him2mono] at hsecond
          cases hvi : v i
          · rfl
          · exfalso
            have hbad : true ≤ false := by simpa [hvi] using hsecond
            exact absurd hbad true_le_false_false
    · have hprefix_false : ∀ i : Fin w, i.val + 1 < w → v i = false := by
        intro i hi
        cases hvi : v i
        · rfl
        · exfalso
          exact hpre ⟨i, hi, hvi⟩
      let last : Fin w := ⟨w - 1, by omega⟩
      have hlast_val : last.val + 1 = w := by simp [last]; omega
      by_cases hvlast : v last = true
      · let j : Fin (w + 1) := ⟨w, Nat.lt_succ_self w⟩
        refine ⟨j, ?_⟩
        funext i
        have hcand : cand w j i = decide (i.val + 1 = w) := by
          have h2 : j.val = w := by simp [j]
          simp [cand, h2]
        rw [hcand]
        by_cases hi : i.val + 1 = w
        · rw [decide_eq_true hi]
          have hi_last : i = last := by
            apply Fin.ext
            simp [last]
            omega
          rw [hi_last, hvlast]
        · rw [decide_eq_false hi]
          exact (hprefix_false i (by have := i.isLt; omega)).symm
      · have hvlast_false : v last = false := by
          cases h : v last <;> simp_all
        let j : Fin (w + 1) := ⟨w - 1, by omega⟩
        refine ⟨j, ?_⟩
        funext i
        have hcand : cand w j i = false := by
          have h1 : ¬ (j.val + 1 < w) := by simp [j]; omega
          have h2 : ¬ (j.val = w) := by simp [j]; omega
          simp [cand, h1, h2]
        rw [hcand]
        by_cases hi : i.val + 1 = w
        · have hi_last : i = last := by
            apply Fin.ext
            simp [last]
            omega
          rw [hi_last, hvlast_false]
        · exact (hprefix_false i (by have := i.isLt; omega)).symm

lemma chainOk_card_le (w : ℕ) :
    Fintype.card { v : Fin w → Bool // ChainOk w v } ≤ w + 1 := by
  classical
  let candSet : Finset (Fin w → Bool) := Finset.univ.image (cand w)
  have hcand_card : candSet.card ≤ w + 1 := by
    calc candSet.card ≤ (Finset.univ : Finset (Fin (w + 1))).card := Finset.card_image_le
      _ = w + 1 := by simp
  have hsub : Finset.univ.filter (ChainOk w) ⊆ candSet := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases exists_cand_of_chainOk w v hv.2 with ⟨j, hj⟩
    rw [Finset.mem_image]
    exact ⟨j, Finset.mem_univ j, hj⟩
  have hcardeq : Fintype.card { v : Fin w → Bool // ChainOk w v } =
      (Finset.univ.filter (ChainOk w)).card := by
    rw [Fintype.card_subtype]
  calc Fintype.card { v : Fin w → Bool // ChainOk w v }
      = (Finset.univ.filter (ChainOk w)).card := hcardeq
    _ ≤ candSet.card := Finset.card_le_card hsub
    _ ≤ w + 1 := hcand_card


lemma chainOk_finset_card_le (w : ℕ) :
    (Finset.univ.filter (fun v : Fin w → Bool => ChainOk w v)).card ≤ w + 1 := by
  have h := chainOk_card_le w
  rwa [Fintype.card_subtype] at h

/-- Claim 1 applied to the actual word `W1(t),...,W1(t+w-1)`: it satisfies
the finite predicate `ChainOk`. -/
lemma chainOk_of_white_run {c W1 E1 E2 : ℕ → Bool}
    (hC : ∀ t : ℕ, c (t + 1) = Bool.xor (W1 t) (c t || E1 t))
    (hE : ∀ t : ℕ, E1 (t + 1) = Bool.xor (c t) (E1 t || E2 t))
    {t w : ℕ} (hw : 1 ≤ w)
    (hc : ∀ i < w, c (t + i) = false)
    (hend : c (t + w) = true) :
    ChainOk w (fun i : Fin w => W1 (t + i.val)) := by
  have hchain := white_run_W1_chain hC hE hw hc hend
  constructor
  · intro i j hij hjw
    exact hchain.1 i.val j.val hij hjw
  · intro i j hij hlast
    have hiw : i.val + 2 ≤ w := by omega
    have h := hchain.2 i.val hiw
    have hjval : j.val = w - 1 := by omega
    simpa [hjval] using h

/-- `v` is a length-`w` west word compatible with some rule-30 orbit whose
center starts with a white run `0^w 1`. -/
def WhiteRunCompatibleW1 (w : ℕ) (v : Fin w → Bool) : Prop :=
  ∃ (c W1 E1 E2 : ℕ → Bool) (t : ℕ),
    SeamEqs c W1 E1 E2 ∧
      (∀ i < w, c (t + i) = false) ∧
      c (t + w) = true ∧
      v = fun i : Fin w => W1 (t + i.val)

/-- Claim 1 counting conclusion: any finite set of length-`w` west words
compatible with some rule-30 orbit whose center starts with a white run
`0^w 1` has cardinal at most `w+1`. -/
theorem compatible_W1_card_le (w : ℕ) (S : Finset (Fin w → Bool))
    (hS : ∀ v ∈ S, WhiteRunCompatibleW1 w v) : S.card ≤ w + 1 := by
  classical
  by_cases hw0 : w = 0
  · subst w
    have hle : S.card ≤ Fintype.card (Fin 0 → Bool) := Finset.card_le_univ S
    simpa using hle
  · have hw : 1 ≤ w := by omega
    have hsub : S ⊆ Finset.univ.filter (fun v : Fin w → Bool => ChainOk w v) := by
      intro v hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, ?_⟩
      obtain ⟨c, W1, E1, E2, t, hseam, hc, hend, heq⟩ := hS v hv
      obtain ⟨hC, hE⟩ := hseam
      rw [heq]
      exact chainOk_of_white_run hC hE hw hc hend
    calc
      S.card ≤ (Finset.univ.filter (fun v : Fin w → Bool => ChainOk w v)).card :=
        Finset.card_le_card hsub
      _ ≤ w + 1 := chainOk_finset_card_le w

end SeamAudit


open SeamAudit

#print axioms SeamAudit.E1_le_succ_of_white
#print axioms SeamAudit.E1_mono_on_white_run
#print axioms SeamAudit.white_run_W1_chain
#print axioms SeamAudit.claim2_switch
#print axioms SeamAudit.exists_cand_of_chainOk
#print axioms SeamAudit.chainOk_card_le
#print axioms SeamAudit.chainOk_finset_card_le
#print axioms SeamAudit.compatible_W1_card_le

/- Coordinator-added axiom audit for helper declarations. -/
#print axioms SeamAudit.W1_eq_E1_of_white_white
#print axioms SeamAudit.not_W1_eq_E1_of_white_black
#print axioms SeamAudit.true_le_false_false
#print axioms SeamAudit.chainOk_of_white_run
