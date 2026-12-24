import Mathlib

/-!
# Audit of the entropy-to-nonexistence inference for Rule 30 seam prefixes

This file formalizes the logical skeleton behind the Claim 3 gap:

* `konig_binary`: a prefix-closed binary tree with nodes at every level has
  an infinite branch (the Kőnig compactness step).
* `zeroTree`: a tree whose level-`N` prefix count is exactly `1`, yet it has
  a unique infinite branch.  Thus even an entropy-0 prefix bound is compatible
  with a singleton survivor.
* `unaryDeadTree`: a prefix-closed tree with a unique infinite branch but
  with linearly many (unbounded-depth) dead-end prefixes at every level.
* `toySeam*`: a two-state seam toy model satisfying the two seam recurrences
  of Claims 1--2 for every center sequence, with a unique `W1` sequence for
  every center sequence (prefix count 1), including a finite-support survivor
  for the constant-zero center.
* `noInfiniteLift`: one-step local witness edges in a projected graph may all
  exist while no infinite matching sequence of east states exists; hence a
  projected cycle/SCC alone is not a sideways impedance-matching theorem.

All theorems are proved without `sorry`; standard axioms are printed at the end.
-/

namespace Audit

set_option autoImplicit false

/-! ## 1. Kőnig's lemma for binary prefix trees -/

def PrefixClosed (T : Set (List Bool)) : Prop :=
  ∀ ⦃w : List Bool⦄ ⦃k : ℕ⦄, w ∈ T → k ≤ w.length → w.take k ∈ T

def Good (T : Set (List Bool)) (l : List Bool) : Prop :=
  l ∈ T ∧ ∀ m ≥ l.length, ∃ w ∈ T, w.length = m ∧ l <+: w

lemma good_nil {T : Set (List Bool)} (hne : ∀ m, ∃ w ∈ T, w.length = m) :
    Good T [] := by
  obtain ⟨w, hwT, hwlen⟩ := hne 0
  have hw : w = [] := by simpa using hwlen
  subst hw
  exact ⟨hwT, fun m _ => by
    obtain ⟨w, hwT, hwlen⟩ := hne m
    exact ⟨w, hwT, hwlen, List.nil_prefix⟩⟩

lemma prefix_take_of_prefix {l w : List Bool} (h : l <+: w) {m : ℕ}
    (hlm : l.length ≤ m) (hmw : m ≤ w.length) :
    l <+: w.take m ∧ (w.take m).length = m := by
  constructor
  · have htake := h.take m
    rwa [List.take_of_length_le hlm] at htake
  · rw [List.length_take]
    omega

lemma good_child {T : Set (List Bool)} (hT : PrefixClosed T)
    {l : List Bool} (hl : Good T l) :
    ∃ b : Bool, Good T (l ++ [b]) := by
  classical
  have hchoice : ∃ b : Bool, ∀ m ≥ l.length + 1,
      ∃ w ∈ T, w.length = m ∧ (l ++ [b]) <+: w := by
    by_contra hcon
    have hc : ∀ b : Bool, ∃ m, m ≥ l.length + 1 ∧
        ∀ w ∈ T, w.length = m → ¬ (l ++ [b]) <+: w := by
      intro b
      have hb : ¬ (∀ m ≥ l.length + 1,
          ∃ w ∈ T, w.length = m ∧ (l ++ [b]) <+: w) := fun hb => hcon ⟨b, hb⟩
      push Not at hb
      exact hb
    choose mb hmb using hc
    let M := max (mb false) (mb true)
    have hMge : l.length ≤ M := by
      have h1 : l.length + 1 ≤ mb false := (hmb false).1
      have h2 : mb false ≤ M := le_max_left _ _
      omega
    obtain ⟨w, hwT, hwlen, hlw⟩ := hl.2 M hMge
    rcases hlw with ⟨r, rfl⟩
    have hrpos : 0 < r.length := by
      have h1 : l.length + 1 ≤ mb false := (hmb false).1
      have h2 : mb false ≤ M := le_max_left _ _
      have h3 : l.length + r.length = M := by simpa using hwlen
      omega
    rcases r with _ | ⟨b, t⟩
    · simp at hrpos
    · have hpref : l ++ [b] <+: (l ++ b :: t) := by
        refine ⟨t, ?_⟩
        simp [List.append_assoc]
      have hmb_ge : (l ++ [b]).length ≤ mb b := by
        simpa using (hmb b).1
      have hmb_le_M : mb b ≤ (l ++ b :: t).length := by
        have hbM : mb b ≤ M := by
          cases b <;> simp [M]
        exact hbM.trans_eq hwlen.symm
      obtain ⟨hpref_take, hlen_take⟩ :=
        prefix_take_of_prefix hpref hmb_ge hmb_le_M
      have hmem_take : (l ++ b :: t).take (mb b) ∈ T := hT hwT hmb_le_M
      exact ((hmb b).2 ((l ++ b :: t).take (mb b)) hmem_take hlen_take) hpref_take
  obtain ⟨b, hb⟩ := hchoice
  refine ⟨b, ?_, ?_⟩
  · obtain ⟨w, hwT, hwlen, hpref⟩ := hb (l.length + 1) (le_refl _)
    have hw : l ++ [b] = w := by
      apply hpref.eq_of_length
      simp [hwlen]
    rw [hw]
    exact hwT
  · intro m hm
    apply hb m
    simpa using hm

noncomputable def goodStep (T : Set (List Bool)) (hT : PrefixClosed T)
    (p : {l : List Bool // Good T l}) : {l : List Bool // Good T l} :=
  let b := Classical.choose (good_child hT p.2)
  ⟨p.1 ++ [b], Classical.choose_spec (good_child hT p.2)⟩

noncomputable def goodState (T : Set (List Bool)) (hT : PrefixClosed T)
    (hne : ∀ m, ∃ w ∈ T, w.length = m) (n : ℕ) :
    {l : List Bool // Good T l} :=
  Nat.rec ⟨[], good_nil hne⟩ (fun _ p => goodStep T hT p) n

lemma goodState_length (T : Set (List Bool)) (hT : PrefixClosed T)
    (hne : ∀ m, ∃ w ∈ T, w.length = m) (n : ℕ) :
    (goodState T hT hne n).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show (goodStep T hT (goodState T hT hne n)).1.length = n + 1
      simp [goodStep, ih]

lemma goodState_prefix_step (T : Set (List Bool)) (hT : PrefixClosed T)
    (hne : ∀ m, ∃ w ∈ T, w.length = m) (n : ℕ) :
    (goodState T hT hne n).1 <+: (goodState T hT hne (n + 1)).1 := by
  show (goodState T hT hne n).1 <+: (goodStep T hT (goodState T hT hne n)).1
  exact List.prefix_append _ _

lemma goodState_prefix (T : Set (List Bool)) (hT : PrefixClosed T)
    (hne : ∀ m, ∃ w ∈ T, w.length = m) {m n : ℕ} (hmn : m ≤ n) :
    (goodState T hT hne m).1 <+: (goodState T hT hne n).1 := by
  induction n with
  | zero =>
      have hm : m = 0 := by omega
      subst hm
      exact ⟨[], by simp⟩
  | succ n ih =>
      by_cases hle : m ≤ n
      · exact (ih hle).trans (goodState_prefix_step T hT hne n)
      · have hm : m = n + 1 := by omega
        subst hm
        exact ⟨[], by simp⟩

noncomputable def konigBranch (T : Set (List Bool)) (hT : PrefixClosed T)
    (hne : ∀ m, ∃ w ∈ T, w.length = m) (n : ℕ) : Bool :=
  (goodState T hT hne (n + 1)).1.get ⟨n, by
    rw [goodState_length]
    omega⟩

/-- **Kőnig's lemma (binary case).**  A prefix-closed set of binary words
meeting every length has an infinite branch. -/
theorem konig_binary (T : Set (List Bool)) (hT : PrefixClosed T)
    (hne : ∀ m, ∃ w ∈ T, w.length = m) :
    ∃ f : ℕ → Bool, ∀ n, List.ofFn (fun i : Fin n => f i) ∈ T := by
  refine ⟨konigBranch T hT hne, ?_⟩
  intro n
  have hEq : List.ofFn (fun i : Fin n => konigBranch T hT hne i) =
      (goodState T hT hne n).1 := by
    apply List.ext_getElem
    · simp [goodState_length]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, konigBranch]
      have hnlen : (goodState T hT hne n).1.length = n := goodState_length T hT hne n
      have hpref : (goodState T hT hne (i + 1)).1 <+: (goodState T hT hne n).1 :=
        goodState_prefix T hT hne (by omega)
      have hlen : i < (goodState T hT hne (i + 1)).1.length := by
        rw [goodState_length]
        omega
      exact hpref.getElem hlen
  rw [hEq]
  exact (goodState T hT hne n).2.1

/-! ## 2. A singleton tree: entropy-0 bound still allows a unique survivor -/

def zeroTree : Set (List Bool) := {l | ∀ b ∈ l, b = false}

lemma zeroTree_prefixClosed : PrefixClosed zeroTree := by
  intro w k hw hk b hb
  exact hw b (List.mem_of_mem_take hb)

lemma zeroTree_nonempty_level (n : ℕ) :
    ∃ w ∈ zeroTree, w.length = n := by
  refine ⟨List.replicate n false, ?_, by simp⟩
  intro b hb
  rw [List.mem_replicate] at hb
  exact hb.2

lemma zeroTree_branch_unique (f : ℕ → Bool)
    (hf : ∀ n, List.ofFn (fun i : Fin n => f i) ∈ zeroTree) :
    ∀ n, f n = false := by
  intro n
  have h := hf (n + 1)
  apply h
  rw [List.mem_iff_getElem]
  refine ⟨n, by simp, ?_⟩
  rw [List.getElem_ofFn (by simp)]

lemma zeroTree_all_false_branch (n : ℕ) :
    List.ofFn (fun _ : Fin n => false) ∈ zeroTree := by
  intro b hb
  rw [List.mem_iff_getElem] at hb
  rcases hb with ⟨i, hi, rfl⟩
  rw [List.getElem_ofFn hi]

theorem zeroTree_unique_infinite_branch :
    (∃ f : ℕ → Bool, ∀ n, List.ofFn (fun i : Fin n => f i) ∈ zeroTree) ∧
    (∀ f g : ℕ → Bool,
      (∀ n, List.ofFn (fun i : Fin n => f i) ∈ zeroTree) →
      (∀ n, List.ofFn (fun i : Fin n => g i) ∈ zeroTree) → f = g) := by
  constructor
  · exact ⟨fun _ => false, fun n => zeroTree_all_false_branch n⟩
  · intro f g hf hg
    funext n
    rw [zeroTree_branch_unique f hf n, zeroTree_branch_unique g hg n]

/-- A prefix tree with exactly one word at every level still has a unique
infinite branch.  Any upper bound `α^N` with `α ≥ 1` is satisfied. -/
theorem zeroTree_singleton_bound (N : ℕ) :
    (Nat.card {v : Fin N → Bool // List.ofFn v ∈ zeroTree} : ℚ) ≤
      ((339 : ℚ) / 250) ^ N := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card {v : Fin N → Bool // List.ofFn v ∈ zeroTree} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => false, ?_⟩, ?_⟩
    · intro b hb
      rw [List.mem_iff_getElem] at hb
      rcases hb with ⟨i, hi, rfl⟩
      rw [List.getElem_ofFn hi]
    · intro ⟨v, hv⟩
      apply Subtype.ext
      funext i
      have hmem : v i ∈ List.ofFn v := by
        rw [List.mem_iff_getElem]
        refine ⟨i.val, by simp, ?_⟩
        rw [List.getElem_ofFn (by simp)]
      exact hv (v i) hmem
  rw [hcard]
  have hα : (1 : ℚ) ≤ (339 : ℚ) / 250 := by norm_num
  exact one_le_pow₀ hα


/-! ## 2b. Exponential dead-end prefixes with a unique infinite branch -/

/-- Prefix tree in which any branch containing a `true` at position `n`
must die by length `2n+2`.  At level `2m` there are at least `2^(m-1)`
prefixes, yet the all-zero path is the unique infinite branch. -/
def grownTree : Set (List Bool) :=
  {l | (∀ i : ℕ, l[i]? ≠ some true) ∨
       ∃ n : ℕ, l[n]? = some true ∧ (∀ i : ℕ, i < n → l[i]? ≠ some true) ∧
         l.length ≤ 2 * n + 1}

lemma grownTree_prefixClosed : PrefixClosed grownTree := by
  intro w k hw hk
  unfold grownTree at hw
  rcases hw with hall | ⟨n, hn, hbefore, hlen⟩
  · left
    intro i
    rw [List.getElem?_take]
    split_ifs with hik
    · exact hall i
    · simp
  · by_cases hkn : k ≤ n
    · left
      intro i
      rw [List.getElem?_take]
      split_ifs with hik
      · exact hbefore i (lt_of_lt_of_le hik hkn)
      · simp
    · right
      have hnk : n < k := by omega
      refine ⟨n, ?_, ?_, ?_⟩
      · rw [List.getElem?_take]
        simp [hnk, hn]
      · intro i hin
        rw [List.getElem?_take]
        simp [lt_trans hin hnk, hbefore i hin]
      · have htlen : (w.take k).length ≤ w.length := by
          rw [List.length_take]
          exact Nat.min_le_right _ _
        omega

lemma grownTree_unique_branch (f : ℕ → Bool)
    (hf : ∀ n, List.ofFn (fun i : Fin n => f i) ∈ grownTree) :
    ∀ n, f n = false := by
  intro n
  by_contra hfalse
  have hftrue : f n = true := by
    cases hfn : f n with
    | false => exact absurd hfn hfalse
    | true => rfl
  let H : ∃ i, f i = true := ⟨n, hftrue⟩
  let j := Nat.find H
  have hj_true : f j = true := Nat.find_spec H
  have hj_min : ∀ i < j, f i = false := by
    intro i hi
    have hnot : f i ≠ true := by
      intro h; exact Nat.find_min H hi h
    cases hfi : f i with
    | false => rfl
    | true => exact absurd hfi hnot
  let L := 2 * j + 2
  have hL := hf L
  unfold grownTree at hL
  have hjL : j < (List.ofFn (fun i : Fin L => f i)).length := by
    simp [L]; omega
  have hmem_j : (List.ofFn (fun i : Fin L => f i))[j]? = some true := by
    rw [List.getElem?_eq_getElem hjL]
    rw [List.getElem_ofFn hjL]
    simp [hj_true]
  rcases hL with hall | ⟨r, hr, hr_min, hr_len⟩
  · exact hall j hmem_j
  · have hrs := hr
    rw [List.getElem?_eq_some_iff] at hrs
    obtain ⟨hr_lt_len, hr_val⟩ := hrs
    have hr_lt_L : r < L := by
      have hlen : (List.ofFn (fun i : Fin L => f i)).length = L := List.length_ofFn
      omega
    have hr_f : f r = true := by
      rw [List.getElem_ofFn hr_lt_len] at hr_val
      simpa using hr_val
    have hjr : j ≤ r := Nat.find_min' H hr_f
    have hrj : r ≤ j := by
      by_contra hlt
      have hrjlt : j < r := by omega
      exact hr_min j hrjlt hmem_j
    have hr_eq : r = j := le_antisymm hrj hjr
    subst hr_eq
    have hlenL : (List.ofFn (fun i : Fin L => f i)).length = L := List.length_ofFn
    omega

lemma grownTree_all_false_branch (n : ℕ) :
    List.ofFn (fun _ : Fin n => false) ∈ grownTree := by
  unfold grownTree
  left
  intro i
  by_cases hi : i < (List.ofFn (fun _ : Fin n => false)).length
  · rw [List.getElem?_eq_getElem hi, List.getElem_ofFn hi]
    simp
  · rw [List.getElem?_eq_none (by omega)]
    simp

theorem grownTree_unique_infinite_branch :
    (∃ f : ℕ → Bool, ∀ n, List.ofFn (fun i : Fin n => f i) ∈ grownTree) ∧
    (∀ f g : ℕ → Bool,
      (∀ n, List.ofFn (fun i : Fin n => f i) ∈ grownTree) →
      (∀ n, List.ofFn (fun i : Fin n => g i) ∈ grownTree) → f = g) := by
  constructor
  · exact ⟨fun _ => false, fun n => grownTree_all_false_branch n⟩
  · intro f g hf hg
    funext n
    rw [grownTree_unique_branch f hf n, grownTree_unique_branch g hg n]

noncomputable def growMap (m : ℕ) (hm : 1 ≤ m) (v : Fin (m - 1) → Bool) :
    Fin (2 * m) → Bool :=
  fun i =>
    if h1 : i.val < m then false
    else if h2 : i.val = m then true
    else v ⟨i.val - (m + 1), by have := i.isLt; omega⟩

lemma growMap_mem (m : ℕ) (hm : 1 ≤ m) (v : Fin (m - 1) → Bool) :
    List.ofFn (growMap m hm v) ∈ grownTree := by
  unfold grownTree
  right
  refine ⟨m, ?_, ?_, ?_⟩
  · have hm2 : m < (List.ofFn (growMap m hm v)).length := by
      rw [List.length_ofFn]; omega
    rw [List.getElem?_eq_getElem hm2]
    rw [List.getElem_ofFn hm2]
    simp [growMap]
  · intro i hi
    have hi2 : i < (List.ofFn (growMap m hm v)).length := by
      rw [List.length_ofFn]; omega
    rw [List.getElem?_eq_getElem hi2]
    rw [List.getElem_ofFn hi2]
    simp [growMap, hi]
  · rw [List.length_ofFn]; omega

lemma growMap_injective (m : ℕ) (hm : 1 ≤ m) :
    Function.Injective (growMap m hm) := by
  intro v v' h
  funext j
  have hval := congrFun h ⟨m + 1 + j.val, by have := j.isLt; omega⟩
  have hnot1 : ¬ m + 1 + j.val < m := by omega
  have hnot2 : m + 1 + j.val ≠ m := by omega
  have hsub : m + 1 + j.val - (m + 1) = j.val := by omega
  simp [growMap, hnot1, hnot2, hsub] at hval
  simpa using hval

/-- At even level `2m`, `grownTree` has at least `2^(m-1)` nodes. -/
theorem grownTree_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    2 ^ (m - 1) ≤ Nat.card {v : Fin (2 * m) → Bool // List.ofFn v ∈ grownTree} := by
  classical
  let target := {v : Fin (2 * m) → Bool // List.ofFn v ∈ grownTree}
  let f : (Fin (m - 1) → Bool) → target :=
    fun v => ⟨growMap m hm v, growMap_mem m hm v⟩
  have hf : Function.Injective f := by
    intro v v' h
    apply growMap_injective m hm
    exact congrArg Subtype.val h
  have hle : Nat.card (Fin (m - 1) → Bool) ≤ Nat.card target :=
    Nat.card_le_card_of_injective f hf
  have hdom : Nat.card (Fin (m - 1) → Bool) = 2 ^ (m - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hdom] at hle
  exact hle

lemma r_pow_nine_gt_two : (2 : ℚ) < (125000 / 114921 : ℚ) ^ 9 := by
  norm_num

lemma r_pow_gt_two (m : ℕ) (hm : 9 ≤ m) :
    (2 : ℚ) < (125000 / 114921 : ℚ) ^ m := by
  have h9 : (2 : ℚ) < (125000 / 114921 : ℚ) ^ 9 := r_pow_nine_gt_two
  have h1 : (1 : ℚ) ≤ (125000 / 114921 : ℚ) := by norm_num
  have hpow : (1 : ℚ) ≤ (125000 / 114921 : ℚ) ^ (m - 9) := one_le_pow₀ h1
  have hmul : (125000 / 114921 : ℚ) ^ 9 * 1 ≤
      (125000 / 114921 : ℚ) ^ 9 * (125000 / 114921 : ℚ) ^ (m - 9) := by
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have heq : (125000 / 114921 : ℚ) ^ 9 * (125000 / 114921 : ℚ) ^ (m - 9) =
      (125000 / 114921 : ℚ) ^ m := by
    rw [← pow_add]
    congr 1
    omega
  linarith

/-- For `m ≥ 9`, level `2m` of `grownTree` has more than `(339/250)^(2m)`
prefixes, while it still has a unique infinite branch. -/
theorem grownTree_exceeds_alpha (m : ℕ) (hm : 9 ≤ m) :
    ((339 : ℚ) / 250) ^ (2 * m) <
      (Nat.card {v : Fin (2 * m) → Bool // List.ofFn v ∈ grownTree} : ℚ) := by
  have hlow := grownTree_lower_bound m (by omega)
  have hlowq : ((2 ^ (m - 1) : ℕ) : ℚ) ≤
      (Nat.card {v : Fin (2 * m) → Bool // List.ofFn v ∈ grownTree} : ℚ) := by
    exact_mod_cast hlow
  have hineq : ((339 : ℚ) / 250) ^ (2 * m) < ((2 ^ (m - 1) : ℕ) : ℚ) := by
    let a : ℚ := (339 : ℚ) / 250
    let r : ℚ := 125000 / 114921
    have hapos : 0 < a := by norm_num [a]
    have hreq : r = 2 / a ^ 2 := by norm_num [r, a]
    have hrpow : (2 : ℚ) < r ^ m := r_pow_gt_two m hm
    have hpos : 0 < (a ^ 2) ^ m := by positivity
    have hrm : r ^ m = 2 ^ m / (a ^ 2) ^ m := by
      rw [hreq, div_pow]
    rw [hrm] at hrpow
    have hmul : 2 * ((a ^ 2) ^ m) < 2 ^ m := by
      rw [lt_div_iff₀ hpos] at hrpow
      linarith
    have ha2 : (a ^ 2) ^ m = a ^ (2 * m) := by
      rw [← pow_mul]
    rw [ha2] at hmul
    have hp : (2 : ℚ) ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [hp] at hmul
    have hcast : ((2 ^ (m - 1) : ℕ) : ℚ) = (2 : ℚ) ^ (m - 1) := by norm_num
    rw [hcast]
    nlinarith
  exact lt_of_lt_of_le hineq hlowq

/-! ## 3. A finite-support survivor in the actual Rule 30 orbit -/

def rule30 (l c r : Bool) : Bool := Bool.xor l (c || r)

def zeroSpaceTime : ℤ → ℤ → Bool := fun _ _ => false

lemma rule30_zero_fixed (t j : ℤ) :
    zeroSpaceTime (t + 1) j =
      rule30 (zeroSpaceTime t (j - 1)) (zeroSpaceTime t j) (zeroSpaceTime t (j + 1)) := by
  simp [zeroSpaceTime, rule30]

/-- The all-zero two-sided spacetime is a Rule 30 orbit with empty support. -/
theorem rule30_zero_orbit :
    (∀ t j, zeroSpaceTime (t + 1) j =
      rule30 (zeroSpaceTime t (j - 1)) (zeroSpaceTime t j) (zeroSpaceTime t (j + 1))) ∧
    (∀ t : ℤ, zeroSpaceTime t 0 = false) ∧
    Function.support (fun j : ℤ => zeroSpaceTime 0 j) = ∅ := by
  refine ⟨rule30_zero_fixed, ?_, ?_⟩
  · intro t; rfl
  · ext j; simp [zeroSpaceTime]

/-! ## 4. Seam recurrences with a unique compatible W1 for every center word -/

def ToySeam (c w : ℕ → Bool) : Prop :=
  ∀ t : ℕ, c (t + 1) = Bool.xor (w t) (c t)

def toyE1 : ℕ → Bool := fun _ => false

def toyE2 (c : ℕ → Bool) : ℕ → Bool := c

lemma toySeam_unique (c : ℕ → Bool) : ∃! w : ℕ → Bool, ToySeam c w := by
  refine ⟨fun t => Bool.xor (c (t + 1)) (c t), ?_, ?_⟩
  · intro t
    simp
  · intro w hw
    funext t
    have ht := hw t
    calc
      w t = Bool.xor (Bool.xor (w t) (c t)) (c t) := by simp
      _ = Bool.xor (c (t + 1)) (c t) := by rw [← ht]

/-- Both seam recurrences of Claims 1--2 hold in the toy model with
`E1 ≡ false` and `E2 = c`, for every center sequence `c`. -/
lemma toy_seam_recurrences (c : ℕ → Bool) :
    ∃ w : ℕ → Bool, ToySeam c w ∧
      (∀ t : ℕ, c (t + 1) = Bool.xor (w t) (c t || toyE1 t)) ∧
      (∀ t : ℕ, toyE1 (t + 1) = Bool.xor (c t) (toyE1 t || toyE2 c t)) := by
  obtain ⟨w, hw, _⟩ := toySeam_unique c
  refine ⟨w, hw, ?_, ?_⟩
  · intro t
    simpa [ToySeam, toyE1] using hw t
  · intro t
    simp [toyE1, toyE2]

def CompatiblePrefix (c : ℕ → Bool) (N : ℕ) (v : Fin N → Bool) : Prop :=
  ∃ w : ℕ → Bool, ToySeam c w ∧ ∀ i : Fin N, w i = v i

lemma toy_compatible_prefix_unique (c : ℕ → Bool) (N : ℕ) :
    ∃! v : Fin N → Bool, CompatiblePrefix c N v := by
  obtain ⟨w, hw, huniq⟩ := toySeam_unique c
  refine ⟨fun i => w i, ⟨w, hw, fun _ => rfl⟩, ?_⟩
  rintro v ⟨w', hw', hpref⟩
  have hw'w : w' = w := huniq w' hw'
  funext i
  rw [← hpref i, hw'w]

lemma toy_prefix_count_one (c : ℕ → Bool) (N : ℕ) :
    Nat.card {v : Fin N → Bool // CompatiblePrefix c N v} = 1 := by
  classical
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_eq_one_iff]
  obtain ⟨v0, hv0, huniq⟩ := toy_compatible_prefix_unique c N
  exact ⟨⟨v0, hv0⟩, fun ⟨v, hv⟩ => Subtype.ext (huniq v hv)⟩

/-- For every center sequence, the toy seam model has one compatible `W1`
prefix of every length, hence satisfies any upper bound `α^N` with `α ≥ 1`. -/
theorem toy_prefix_bound (c : ℕ → Bool) (N : ℕ) :
    (Nat.card {v : Fin N → Bool // CompatiblePrefix c N v} : ℚ) ≤
      ((339 : ℚ) / 250) ^ N := by
  rw [toy_prefix_count_one]
  have hα : (1 : ℚ) ≤ (339 : ℚ) / 250 := by norm_num
  exact one_le_pow₀ hα

def zeroCenter : ℕ → Bool := fun _ => false

/-- The constant-zero center has the unique finite-support `W1 = 0^∞`. -/
theorem toy_zero_finite_support :
    ToySeam zeroCenter (fun _ => false) ∧
    (∀ t : ℕ, (fun _ : ℕ => false) t = false) ∧
    Function.support (fun _ : ℕ => false) = ∅ := by
  refine ⟨?_, by intro t; rfl, ?_⟩
  · intro t
    simp [zeroCenter]
  · ext t
    simp

/-- The exact rational constants used in the audit: `α^2 < 2`, and hence
`2^(N/2)` beats `α^N`; we record the arithmetic inequality. -/
theorem alpha_square_lt_two : ((339 : ℚ) / 250) ^ 2 < 2 := by
  norm_num

theorem alpha_gt_one : (1 : ℚ) < (339 : ℚ) / 250 := by
  norm_num

/-! ## 5. Projected cycle with local witnesses but no infinite lift -/

/-- Local edge relation on `(west state, east state)` where the west state is
ignored and the east state must advance by one in `Fin 3`. -/
def liftEdge (p q : Bool × Fin 3) : Prop := q.2.val = p.2.val + 1

/-- Projection of a lifted edge onto the west coordinate. -/
def projEdge (w w' : Bool) : Prop :=
  ∃ e e' : Fin 3, liftEdge (w, e) (w', e')

lemma projEdge_self : projEdge true true := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
  simp [liftEdge]

/-- Every one-step projected self-loop exists, but there is no infinite chain
of matching east states: local cone witnesses do not compose to an infinite
ray. -/
theorem no_infinite_lift :
    ¬ ∃ (w : ℕ → Bool) (e : ℕ → Fin 3),
      ∀ t : ℕ, liftEdge (w t, e t) (w (t + 1), e (t + 1)) := by
  rintro ⟨w, e, he⟩
  have hstep : ∀ t : ℕ, (e (t + 1)).val = (e t).val + 1 := by
    intro t
    exact he t
  have hlin : ∀ t : ℕ, (e t).val = (e 0).val + t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [hstep t, ih]
        omega
  have h3 := hlin 3
  have hlt : (e 3).val < 3 := (e 3).isLt
  omega

end Audit

#print axioms Audit.konig_binary
#print axioms Audit.zeroTree_prefixClosed
#print axioms Audit.zeroTree_nonempty_level
#print axioms Audit.zeroTree_branch_unique
#print axioms Audit.zeroTree_all_false_branch
#print axioms Audit.zeroTree_unique_infinite_branch
#print axioms Audit.zeroTree_singleton_bound
#print axioms Audit.grownTree_prefixClosed
#print axioms Audit.grownTree_unique_branch
#print axioms Audit.grownTree_all_false_branch
#print axioms Audit.grownTree_unique_infinite_branch
#print axioms Audit.growMap_mem
#print axioms Audit.growMap_injective
#print axioms Audit.grownTree_lower_bound
#print axioms Audit.r_pow_nine_gt_two
#print axioms Audit.r_pow_gt_two
#print axioms Audit.grownTree_exceeds_alpha
#print axioms Audit.rule30_zero_fixed
#print axioms Audit.rule30_zero_orbit
#print axioms Audit.toySeam_unique
#print axioms Audit.toy_seam_recurrences
#print axioms Audit.toy_compatible_prefix_unique
#print axioms Audit.toy_prefix_count_one
#print axioms Audit.toy_prefix_bound
#print axioms Audit.toy_zero_finite_support
#print axioms Audit.alpha_square_lt_two
#print axioms Audit.alpha_gt_one
#print axioms Audit.projEdge_self
#print axioms Audit.no_infinite_lift

/- Coordinator-added axiom audit for helper declarations. -/
#print axioms Audit.good_nil
#print axioms Audit.prefix_take_of_prefix
#print axioms Audit.good_child
#print axioms Audit.goodState_length
#print axioms Audit.goodState_prefix_step
#print axioms Audit.goodState_prefix
