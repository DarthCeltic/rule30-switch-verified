import Mathlib

/-!
# Low prefix growth does not exclude infinite survivors

This file is deliberately abstract. It does not assert any Rule 30 theorem.
It formalizes shift-invariant symbolic systems showing the logical gap between
an upper bound on prefix counts and nonexistence of an infinite path.
-/

open Filter Set Function
open scoped Topology

namespace EntropyGap

attribute [local instance] Classical.propDecidable

abbrev Center := ℕ → Bool
abbrev West := ℤ → Bool
abbrev BinPrefix (n : ℕ) := Fin n → Bool
abbrev Compatibility := Center → West → Prop

def prefixSet (R : Compatibility) (c : Center) (n : ℕ) : Set (BinPrefix n) :=
  {u | ∃ w, R c w ∧ ∀ i, u i = w (i : ℤ)}

def zeroCenter : Center := fun _ => false

def zeroWest : West := fun _ => false

/-- Joint center/west words obtained from one compatible infinite pair. -/
def jointPrefixSet (R : Compatibility) (n : ℕ) : Set (BinPrefix n × BinPrefix n) :=
  {p | ∃ c w, R c w ∧ (∀ i, p.1 i = c i) ∧ ∀ i, p.2 i = w (i : ℤ)}

/-- A finite-type singleton: both center and west are identically white. -/
def FixedPairCompat : Compatibility := fun c w =>
  (∀ i, c i = false) ∧ ∀ i, w i = false

theorem fixedPair_survivor : FixedPairCompat zeroCenter zeroWest := by
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem fixedPair_jointPrefixSet (n : ℕ) :
    jointPrefixSet FixedPairCompat n = {(fun _ => false, fun _ => false)} := by
  ext p
  constructor
  · rintro ⟨c, w, ⟨hc, hw⟩, hpc, hpw⟩
    apply Prod.ext
    · funext i
      rw [hpc i]
      exact hc i
    · funext i
      rw [hpw i]
      exact hw (i : ℤ)
  · intro hp
    refine ⟨zeroCenter, zeroWest, fixedPair_survivor, ?_, ?_⟩
    · intro i
      rw [hp]
      rfl
    · intro i
      rw [hp]
      rfl

theorem fixedPair_joint_prefix_ncard (n : ℕ) :
    (jointPrefixSet FixedPairCompat n).ncard = 1 := by
  rw [fixedPair_jointPrefixSet]
  exact Set.ncard_singleton _

/-- Even a joint zero-entropy language can have an infinite survivor. -/
theorem joint_low_growth_does_not_imply_no_survivor :
    ∃ R : Compatibility, (∃ c w, R c w) ∧ ∀ n, (jointPrefixSet R n).ncard = 1 := by
  exact ⟨FixedPairCompat, ⟨zeroCenter, zeroWest, fixedPair_survivor⟩,
    fixedPair_joint_prefix_ncard⟩

def SingletonCompat : Compatibility := fun _ w => ∀ i, w i = false

theorem zeroWest_singleton (c : Center) : SingletonCompat c zeroWest := by
  intro i
  rfl

theorem singleton_prefixSet (c : Center) (n : ℕ) :
    prefixSet SingletonCompat c n = {fun _ => false} := by
  ext u
  constructor
  · rintro ⟨w, hw, hu⟩
    funext i
    rw [hu i]
    exact hw (i : ℤ)
  · intro hu
    refine ⟨zeroWest, zeroWest_singleton c, ?_⟩
    intro i
    rw [hu]
    rfl

theorem singleton_prefix_ncard (c : Center) (n : ℕ) :
    (prefixSet SingletonCompat c n).ncard = 1 := by
  rw [singleton_prefixSet]
  exact Set.ncard_singleton _

theorem singleton_prefix_below_claimed_scale (c : Center) (n : ℕ) :
    ((prefixSet SingletonCompat c n).ncard : ℚ) ≤ (339 / 250 : ℚ) ^ n := by
  rw [singleton_prefix_ncard]
  norm_num only [Nat.cast_one]
  exact one_le_pow₀ (by norm_num)

theorem low_growth_does_not_imply_no_survivor :
    ∃ R : Compatibility,
      (∀ c, ∃ w, R c w) ∧ ∀ c n, (prefixSet R c n).ncard = 1 := by
  refine ⟨SingletonCompat, ?_, singleton_prefix_ncard⟩
  intro c
  exact ⟨zeroWest, zeroWest_singleton c⟩

def AtMostOne (w : West) : Prop :=
  ∀ i j, w i = true → w j = true → i = j

def OneParticleCompat : Compatibility := fun _ w => AtMostOne w

def deltaWest (k : ℤ) : West := fun i => decide (i = k)

theorem deltaWest_atMostOne (k : ℤ) : AtMostOne (deltaWest k) := by
  intro i j hi hj
  simp only [deltaWest, decide_eq_true_eq] at hi hj
  exact hi.trans hj.symm

theorem deltaWest_injective : Injective deltaWest := by
  intro i j h
  apply deltaWest_atMostOne j i j
  · rw [← congrFun h i]
    simp [deltaWest]
  · simp [deltaWest]

theorem infinite_oneParticle_survivors (c : Center) :
    {w | OneParticleCompat c w}.Infinite := by
  apply Set.infinite_of_injective_forall_mem deltaWest_injective
  intro k
  exact deltaWest_atMostOne k

def AtMostOnePrefix {n : ℕ} (u : BinPrefix n) : Prop :=
  ∀ i j, u i = true → u j = true → i = j

theorem oneParticle_prefixSet (c : Center) (n : ℕ) :
    prefixSet OneParticleCompat c n = {u | AtMostOnePrefix u} := by
  ext u
  constructor
  · rintro ⟨w, hw, hu⟩ i j hi hj
    apply Fin.ext
    have h : (i : ℤ) = (j : ℤ) := by
      apply hw (i : ℤ) (j : ℤ)
      · rw [← hu i]
        exact hi
      · rw [← hu j]
        exact hj
    exact_mod_cast h
  · intro hu
    by_cases h : ∃ i, u i = true
    · obtain ⟨i, hi⟩ := h
      refine ⟨deltaWest (i : ℤ), deltaWest_atMostOne _, ?_⟩
      intro j
      by_cases hji : j = i
      · subst j
        simp [deltaWest, hi]
      · have huj : u j = false := by
          apply Bool.eq_false_of_not_eq_true
          intro hj
          exact hji (hu j i hj hi)
        have hz : (j : ℤ) ≠ (i : ℤ) := by
          intro h
          apply hji
          apply Fin.ext
          exact_mod_cast h
        simp [deltaWest, huj, hz]
    · refine ⟨zeroWest, ?_, ?_⟩
      · intro i j hij
        simp [zeroWest] at hij
      · intro j
        have huj : u j = false := by
          apply Bool.eq_false_of_not_eq_true
          intro hj
          exact h ⟨j, hj⟩
        simp [zeroWest, huj]

def optionWord {n : ℕ} : Option (Fin n) → BinPrefix n
  | none => fun _ => false
  | some k => fun i => decide (i = k)

theorem optionWord_atMostOne {n : ℕ} (k : Option (Fin n)) :
    AtMostOnePrefix (optionWord k) := by
  cases k with
  | none =>
      intro i j hi
      simp [optionWord] at hi
  | some k =>
      intro i j hi hj
      simp only [optionWord, decide_eq_true_eq] at hi hj
      exact hi.trans hj.symm

noncomputable def optionEquivOneParticle (n : ℕ) :
    Option (Fin n) ≃ {u : BinPrefix n // AtMostOnePrefix u} := by
  apply Equiv.ofBijective
    (fun k => ⟨optionWord k, optionWord_atMostOne k⟩)
  constructor
  · intro k l h
    cases k with
    | none =>
        cases l with
        | none => rfl
        | some l =>
            exfalso
            have hh := congrArg (fun z : {u : BinPrefix n // AtMostOnePrefix u} => z.val l) h
            simp [optionWord] at hh
    | some k =>
        cases l with
        | none =>
            exfalso
            have hh := congrArg (fun z : {u : BinPrefix n // AtMostOnePrefix u} => z.val k) h
            simp [optionWord] at hh
        | some l =>
            congr 1
            have hh := congrArg (fun z : {u : BinPrefix n // AtMostOnePrefix u} => z.val k) h
            by_cases hkl : k = l
            · exact hkl
            · simp [optionWord, hkl] at hh
  · intro u
    by_cases h : ∃ i, u.val i = true
    · obtain ⟨i, hi⟩ := h
      refine ⟨some i, ?_⟩
      apply Subtype.ext
      funext j
      by_cases hji : j = i
      · subst j
        simp [optionWord, hi]
      · have huj : u.val j = false := by
          apply Bool.eq_false_of_not_eq_true
          intro hj
          exact hji (u.property j i hj hi)
        simp [optionWord, huj, hji]
    · refine ⟨none, ?_⟩
      apply Subtype.ext
      funext j
      have huj : u.val j = false := by
        apply Bool.eq_false_of_not_eq_true
        intro hj
        exact h ⟨j, hj⟩
      simp [optionWord, huj]

theorem oneParticle_fintype_card (n : ℕ) :
    Fintype.card {u : BinPrefix n // AtMostOnePrefix u} = n + 1 := by
  rw [← Fintype.card_congr (optionEquivOneParticle n)]
  simp

theorem oneParticle_prefix_ncard (c : Center) (n : ℕ) :
    (prefixSet OneParticleCompat c n).ncard = n + 1 := by
  classical
  rw [oneParticle_prefixSet]
  let e : {u : BinPrefix n // u ∈ {u | AtMostOnePrefix u}} ≃
      {u : BinPrefix n // AtMostOnePrefix u} := Equiv.refl _
  rw [← Set.fintypeCard_eq_ncard, Fintype.card_congr e]
  exact oneParticle_fintype_card n

theorem oneParticle_fair_mass_tendsto_zero :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) one_lt_two
  have hc : Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa [one_div, div_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  simpa only [← add_div, zero_add] using hn.add hc

theorem atMostOne_shift (w : West) (s : ℤ) (hw : AtMostOne w) :
    AtMostOne (fun i => w (i + s)) := by
  intro i j hi hj
  exact add_right_cancel (hw (i + s) (j + s) hi hj)

theorem atMostOne_iff_forall_ne (w : West) :
    AtMostOne w ↔ ∀ i j, i ≠ j → w i = false ∨ w j = false := by
  constructor
  · intro h i j hij
    by_cases hi : w i = false
    · exact Or.inl hi
    · right
      have hit : w i = true := Bool.eq_true_of_not_eq_false hi
      by_contra hjf
      have hjt : w j = true := Bool.eq_true_of_not_eq_false hjf
      exact hij (h i j hit hjt)
  · intro h i j hi hj
    by_contra hij
    rcases h i j hij with h' | h' <;> simp_all

theorem isClosed_atMostOne : IsClosed {w | AtMostOne w} := by
  have hc (i : ℤ) : IsClosed {w : West | w i = false} :=
    isClosed_eq (continuous_apply i) continuous_const
  have hclosed (i j : ℤ) : IsClosed {w : West | w i = false ∨ w j = false} := by
    exact (hc i).union (hc j)
  rw [show {w | AtMostOne w} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {w : West | w i = false ∨ w j = false} by
    ext w
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact atMostOne_iff_forall_ne w]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => hclosed i j

theorem isCompact_atMostOne : IsCompact {w | AtMostOne w} :=
  isClosed_atMostOne.isCompact

#print axioms fixedPair_survivor
#print axioms fixedPair_jointPrefixSet
#print axioms fixedPair_joint_prefix_ncard
#print axioms joint_low_growth_does_not_imply_no_survivor
#print axioms zeroWest_singleton
#print axioms singleton_prefixSet
#print axioms singleton_prefix_ncard
#print axioms singleton_prefix_below_claimed_scale
#print axioms low_growth_does_not_imply_no_survivor
#print axioms deltaWest_atMostOne
#print axioms deltaWest_injective
#print axioms infinite_oneParticle_survivors
#print axioms oneParticle_prefixSet
#print axioms optionWord_atMostOne
#print axioms oneParticle_fintype_card
#print axioms oneParticle_prefix_ncard
#print axioms oneParticle_fair_mass_tendsto_zero
#print axioms atMostOne_shift
#print axioms atMostOne_iff_forall_ne
#print axioms isClosed_atMostOne
#print axioms isCompact_atMostOne

end EntropyGap
