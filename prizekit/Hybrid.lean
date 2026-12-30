import Ruliology.CellularAutomata.Rule30Prize

/-! # How far a Rule 90 exterior can agree with Rule 30 -/

/-! ## Dial -/
section
/-
The boundary for one extra nonlinear western site.
The linear jump is the Rule30NinetyWest.jump argument in depth coordinates,
with no assumption on how the boundary itself is produced.
-/
open Ruliology.CellularAutomata Rule30Jen
namespace Dial
set_option autoImplicit false
abbrev History := Nat → Int → Bool
abbrev Strip := Nat → Nat → Bool

/-- Four genuine Rule 30 sites. Outside inputs can be arbitrary. -/
def Band (x : History) : Prop := ∀ t : Nat,
  x (t+1) (-2) = rule (x t (-3)) (x t (-2)) (x t (-1)) ∧
  x (t+1) (-1) = rule (x t (-2)) (x t (-1)) (x t 0) ∧
  x (t+1) 0 = rule (x t (-1)) (x t 0) (x t 1) ∧
  x (t+1) 1 = rule (x t 0) (x t 1) (x t 2)

def Flip (x : History) (t : Nat) : Prop := x (t+1) 0 = !(x t 0)

/-- Effective right input for the shifted Rule 90 half-line. -/
def drive (x : History) (t : Nat) := x t (-2) || x t (-1)

theorem high {x : History} (law : Band x) {t : Nat} (now : Flip x t)
    (next : Flip x (t+1)) : drive x t = true := by
  unfold Flip at now next
  rw [(law t).2.2.1] at now
  rw [(law (t+1)).2.2.1, (law t).2.1, (law t).2.2.1] at next
  unfold drive
  revert now next
  exact (show ∀ u w c e f : Bool, rule w c e = (!c) →
    rule (rule u w c) (rule w c e) f = (! (rule w c e)) →
    (u || w) = true by decide) _ _ _ _ _

/-- A black -2 under alternation exposes a black +1 on the nearest white date. -/
theorem expose {x : History} (law : Band x) {t : Nat} (now : Flip x t)
    (next : Flip x (t+1)) (h : x t (-2) = true) :
    if x t 0 then x (t+1) 1 = true else x t 1 = true := by
  unfold Flip at now next
  rw [(law t).2.2.1] at now
  rw [(law (t+1)).2.2.1, (law t).2.1, h, (law t).2.2.1] at next
  revert now next
  exact (show ∀ w c e f : Bool, rule w c e = (!c) →
    rule (rule true w c) (rule w c e) f = (! (rule w c e)) →
    (if c then f = true else e = true) by decide) _ _ _ _

theorem reset {x : History} (law : Band x) {t : Nat} (now : Flip x t)
    (white : x t 0 = false) (on : x t 1 = true) : x (t+2) 1 = false := by
  have n : x (t+1) 0 = true := by rw [now, white]; rfl
  rw [(law (t+1)).2.2.2,n,(law t).2.2.2,white,on]
  rfl

/-- The two -2 sites separated by two ticks cannot both be black. -/
theorem spacing {x : History} (law : Band x) (t : Nat)
    (h : ∀ s, t ≤ s → s ≤ t+3 → Flip x s)
    (a : x t (-2) = true) (b : x (t+2) (-2) = true) : False := by
  have ht := h t (by omega) (by omega)
  have hn := h (t+1) (by omega) (by omega)
  have ha := expose law ht hn a
  have hb := expose law (h (t+2) (by omega) (by omega)) (h (t+3) (by omega) (by omega)) b
  have hc : x (t+2) 0 = x t 0 := by rw [hn,ht,Bool.not_not]
  rw [hc] at hb
  cases c : x t 0 with
  | false =>
    simp only [c, Bool.false_eq_true, ite_false] at ha hb
    exact absurd hb (by rw [reset law ht c ha]; decide)
  | true =>
    simp only [c, ite_true] at ha hb
    have hz : x (t+1) 0 = false := by rw [ht,c]; rfl
    exact absurd hb (by rw [reset law hn hz ha]; decide)

/-- The left of -2 is Rule 90. Depth i+1 denotes site -2-i. -/
def Far (x : History) : Prop := ∀ t i : Nat,
  x (t+1) (-3-(i:Int)) = xor (x t (-4-(i:Int))) (x t (-2-(i:Int)))

def feed (x : History) : Strip
  | t, 0 => drive x t
  | t, i+1 => x t (-2-(i:Int))

def Linear (y : Strip) : Prop := ∀ t i : Nat,
  y (t+1) (i+1) = xor (y t (i+2)) (y t i)

theorem shift {x : History} (law : Band x) (far : Far x) : Linear (feed x) := by
  intro t i
  cases i with
  | zero => exact (law t).1
  | succ i =>
    simp only [feed]
    rw [show -2-((i+1 : Nat):Int) = -3-(i:Int) by omega,
        show -2-((i+2 : Nat):Int) = -4-(i:Int) by omega]
    exact far t i

theorem leap {y : Strip} (law : Linear y) (k t i : Nat) :
    y (t+2^k) (i+2^k) = xor (y t i) (y t (i+2*2^k)) := by
  induction k generalizing t i with
  | zero => rw [Nat.pow_zero, law, Bool.xor_comm]
  | succ k ih =>
    have h : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    rw [show t+2^(k+1) = t+2^k+2^k by omega, show i+2^(k+1) = i+2^k+2^k by omega,
        ih, ih, show i+2^k+2*2^k = i+2*2^k+2^k by omega, ih,
        show i+2*2^k+2*2^k = i+2*2^(k+1) by omega]
    cases y t i <;> cases y t (i+2*2^k) <;> cases y t (i+2*2^(k+1)) <;> rfl

theorem outside {y : Strip} (law : Linear y) {M : Nat}
    (white : ∀ i, M < i → y 0 i = false) (t i : Nat) (h : t+M < i) : y t i = false := by
  induction t generalizing i with
  | zero => exact white i (by omega)
  | succ t ih => rw [show i=i-1+1 by omega, law, ih _ (by omega), ih _ (by omega)]; rfl

def oddBit : Nat → Bool
  | 0 => false
  | k+1 => !(oddBit k)

theorem odd_on (k : Nat) : oddBit (2*k+1) = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,oddBit,oddBit,ih]; rfl

/-- On a hot interval the first k echoes all contribute 1. -/
theorem telescope {y : Strip} (law : Linear y) (k t T : Nat)
    (on : ∀ s, T ≤ s → s ≤ t → y s 0 = true) (lo : 2^k+T ≤ t+1) :
    y t 1 = xor (oddBit k) (y (t+1-2^k) (2^k)) := by
  induction k with
  | zero => simp [oddBit]
  | succ k ih =>
    have b : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have pos : 0 < 2^k := Nat.two_pow_pos _
    have l := leap law k (t+1-2^(k+1)) 0
    rw [Nat.zero_add, Nat.zero_add, ← b, show t+1-2^(k+1)+2^k=t+1-2^k by omega,
      on _ (by omega) (by omega)] at l
    rw [ih (by omega), l, oddBit]
    cases oddBit k <;> cases y (t+1-2^(k+1)) (2^(k+1)) <;> rfl

theorem plateau {y : Strip} (law : Linear y) {M : Nat}
    (white : ∀ i, M < i → y 0 i = false) (k t T : Nat)
    (on : ∀ s, T ≤ s → s ≤ t → y s 0 = true) (lo : 2^k+T ≤ t+1)
    (hi : t+1+M < 2^(k+1)) : y t 1 = oddBit k := by
  rw [telescope law k t T on lo, outside law white _ _ (by rw [Nat.pow_succ] at hi; omega),
      Bool.xor_false]


/-- Any finite support on the far left is allowed, even with arbitrary right inputs.
    For every odd dyadic level sufficiently large, there must already be a failed flip. -/
theorem deadline {x : History} (law : Band x) (far : Far x) {M : Nat}
    (white : ∀ i, M < i → feed x 0 i = false)
    (k T : Nat) (odd : oddBit k = true) (large : T+M+3 < 2^k) :
    ∃ s, T ≤ s ∧ s ≤ 2^k+T+3 ∧ x (s+1) 0 ≠ !(x s 0) := by
  classical
  apply Classical.byContradiction
  intro no
  have h (s : Nat) (lo : T ≤ s) (hi : s ≤ 2^k+T+3) : Flip x s :=
    Classical.byContradiction fun bad => no ⟨s,lo,hi,bad⟩
  have hot (t : Nat) (lo : 2^k+T ≤ t) (hi : t ≤ 2^k+T+2) : x t (-2) = true := by
    have u := plateau (shift law far) white k t T
      (fun s hs hst => high (t := s) law (h _ hs (by omega)) (h _ (by omega) (by omega)))
      (by omega) (by rw [Nat.pow_succ]; omega)
    exact u.trans odd
  exact spacing law (2^k+T) (fun s l r => h s (by omega) r) (hot _ (by omega) (by omega))
    (hot _ (by omega) (by omega))

theorem no_alternation {x : History} (law : Band x) (far : Far x) {M : Nat}
    (white : ∀ i, M < i → feed x 0 i = false) :
    ¬ ∃ T, ∀ t, T ≤ t → Flip x t := by
  rintro ⟨T, h⟩
  have big : 2*(T+M+3)+1 < 2^(2*(T+M+3)+1) := Nat.lt_two_pow_self
  obtain ⟨s,lo,_,fail⟩ := deadline law far white _ T (odd_on (T+M+3)) (by omega)
  exact fail (h s lo)

/-- The actual dot is nonlinear at all depths. Only the four-site hypothesis transfers directly. -/
theorem dot_band : Band cell := by
  intro t
  exact ⟨rfl,rfl,rfl,rfl⟩

def shadow (x : History) : Strip
  | t, 0 => drive x t
  | 0, _+1 => false
  | t+1, i+1 => xor (shadow x t (i+2)) (shadow x t i)

theorem shadow_linear (x : History) : Linear (shadow x) := by
  intro t i; rw [shadow]

def correction (t : Nat) := xor (cell t (-2)) (shadow cell t 1)

/-- With the actual two western inputs fed to a white linear tail, a sustained
alternation costs at least one correction in each pair of positions t,t+2
in every applicable odd-level interval. No assumption of a linear true west. -/
theorem dot_cost (T t k : Nat) (odd : oddBit k = true)
    (lo : 2^k+T ≤ t+1) (hi : t+3 < 2^(k+1))
    (h : ∀ s, T ≤ s → s ≤ t+3 → Flip cell s) :
    correction t = true ∨ correction (t+2) = true := by
  have pos : 0 < 2^k := Nat.two_pow_pos _
  have hot (u : Nat) (hu : t ≤ u) (hu' : u ≤ t+2) : shadow cell u 1 = true := by
    have start (i : Nat) (i0 : 0 < i) : shadow cell 0 i = false := by
      cases i with
      | zero => omega
      | succ i => rw [shadow]
    have v := plateau (shadow_linear cell) start k u T
      (fun s hs hsu => by
        rw [shadow]
        exact high dot_band (h _ hs (by omega)) (h _ (by omega) (by omega)))
      (by omega) (by omega)
    exact v.trans odd
  unfold correction
  rw [hot t (by omega) (by omega), hot (t+2) (by omega) (by omega)]
  have bad := spacing dot_band t (fun s ls rs => h s (by omega) rs)
  cases a : cell t (-2) <;> cases b : cell (t+2) (-2) <;> first | decide | exact False.elim (bad a b)


/-- At a black date, the -2 bit is repeated one tick later. -/
theorem twin {x : History} (law : Band x) {t : Nat} (c : x t 0 = true)
    (a : ∀ u, t ≤ u → u ≤ t+2 → Flip x u) : x (t+1) (-2) = x t (-2) := by
  have n := a t (by omega) (by omega)
  have m := a (t+1) (by omega) (by omega)
  have z := a (t+2) (by omega) (by omega)
  have w : x (t+1) 0 = false := by rw [n,c]; rfl
  have b : x (t+2) 0 = true := by rw [m,w]; rfl
  have v : x (t+2) (-1) = true := by
    unfold Flip at z
    rw [(law (t+2)).2.2.1, b] at z
    cases h : x (t+2) (-1) with
    | true => rfl
    | false => rw [h] at z; contradiction
  rw [(law (t+1)).2.1,w,(law t).2.1,c] at v
  revert v
  exact (show ∀ u v f : Bool, rule v (rule u f true) false = true → v = u by decide)
    _ _ _

theorem third {x : History} (law : Band x) {t : Nat}
    (a : Flip x t) (b : Flip x (t+1)) : x t (-3) = !(x (t+1) (-2)) := by
  have e : x (t+1) (-2) = xor (x t (-3)) (drive x t) := (law t).1
  rw [e,high law a b]
  cases x t (-3) <;> rfl

def ThreeGate (x : History) (t : Nat) := x t (-3) || x t (-2)

theorem black_gate {x : History} (law : Band x) {t : Nat} (c : x t 0 = true)
    (a : ∀ u, t ≤ u → u ≤ t+2 → Flip x u) : ThreeGate x t = true := by
  unfold ThreeGate
  rw [third law (a t (by omega) (by omega)) (a _ (by omega) (by omega)), twin law c a]
  cases x t (-2) <;> rfl

def Site (x : History) (j : Int) : Prop :=
  ∀ t : Nat, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1))

/-- From -4 on we only use Rule 90 on the tail. -/
def Tail90 (x : History) (T : Nat) : Prop :=
  ∀ t : Nat, T ≤ t → ∀ i : Nat,
    x (t+1) (-4-(i:Int)) = xor (x t (-5-(i:Int))) (x t (-3-(i:Int)))

/-- Under sustained alternation the fourth western Rule 30 update
is exactly Rule 90. The apparently extra OR contribution there vanishes. -/
theorem inactive_fourth {x : History} (law : Band x) (s3 : Site x (-3))
    (s4 : Site x (-4)) {t : Nat} (a : ∀ u, t ≤ u → u ≤ t+4 → Flip x u) :
    x (t+1) (-4) = xor (x t (-5)) (x t (-3)) := by
  have m := third (t := t) law (a _ (by omega) (by omega)) (a _ (by omega) (by omega))
  have n := third (t := t+1) law (a _ (by omega) (by omega)) (a _ (by omega) (by omega))
  have u : x (t+1) (-3) = rule (x t (-4)) (x t (-3)) (x t (-2)) := s3 t
  have v : x (t+1) (-4) = rule (x t (-5)) (x t (-4)) (x t (-3)) := s4 t
  rw [v]
  cases e : x t (-3) with
  | true => cases x t (-4) <;> rfl
  | false =>
    rw [e] at m u
    have b : x (t+1) (-2) = true := by
      cases h : x (t+1) (-2) <;> rw [h] at m <;> first | contradiction | rfl
    have off : x (t+3) (-2) = false := by
      cases h : x (t+3) (-2) with
      | false => rfl
      | true => exact False.elim (spacing law (t+1) (fun i l r => a i (by omega) r) b h)
    have diff : x t (-2) ≠ x (t+2) (-2) := by
      cases c : x t 0 with
      | true =>
        have c' : x (t+2) 0 = true := by rw [a (t+1) (by omega) (by omega),a t (by omega) (by omega),c]; rfl
        have eq := twin law c (fun i l r => a i l (by omega))
        have eq' := twin law c' (fun i l r => a i (by omega) r)
        rw [← eq, ← eq', b, off]
        decide
      | false =>
        have c' : x (t+1) 0 = true := by rw [a t (by omega) (by omega),c]; rfl
        have eq := twin law c' (fun i l r => a i (by omega) (by omega))
        have z := spacing law t (fun i l r => a i l (by omega))
        intro he
        exact z (he.trans (eq.trans b)) (eq.trans b)
    exact (show ∀ i j h k l : Bool, h ≠ j → i = (!j) → i = rule k false h →
      rule l k false = xor l false by decide) _ _ _ _ _ diff n u


/-- Decimate both time and depth on the black phase of the proposed clock. -/
def sampled (x : History) (T : Nat) : Strip
  | n, 0 => ThreeGate x (T+2*n)
  | n, i+1 => x (T+2*n) (-4-2*(i:Int))

theorem sample_step {x : History} {T : Nat} (s3 : Site x (-3)) (far : Tail90 x T) :
    Linear (sampled x T) := by
  intro n i
  let t := T+2*n
  have ht : T ≤ t := by unfold t; omega
  have both (j : Nat) :
      x (t+2) (-4-(j:Int)) = xor (x (t+1) (-5-(j:Int))) (x (t+1) (-3-(j:Int))) :=
    far (t+1) (by omega) j
  have down (j : Nat) :
      x (t+1) (-5-(j:Int)) = xor (x t (-6-(j:Int))) (x t (-4-(j:Int))) := by
    have d := far t ht (j+1)
    rw [show -4-((j+1:Nat):Int) = -5-(j:Int) by omega,
        show -5-((j+1:Nat):Int) = -6-(j:Int) by omega,
        show -3-((j+1:Nat):Int) = -4-(j:Int) by omega] at d
    exact d
  have cut (j : Nat) (r : Bool)
      (e : x (t+1) (-3-(j:Int)) = xor (x t (-4-(j:Int))) r) :
      x (t+2) (-4-(j:Int)) = xor (x t (-6-(j:Int))) r := by
    rw [both,down,e]
    exact (show ∀ a b c : Bool, xor (xor a b) (xor b c) = xor a c by decide) _ _ _
  cases i with
  | zero =>
    have e : x (t+1) (-3) = xor (x t (-4)) (ThreeGate x t) := s3 t
    simp only [sampled, show T+2*(n+1) = t+2 by unfold t; omega]
    exact cut 0 _ e
  | succ i =>
    have e := far t ht (2*i+1)
    rw [show -4-((2*i+1:Nat):Int) = -3-((2*(i+1):Nat):Int) by omega,
        show -5-((2*i+1:Nat):Int) = -4-((2*(i+1):Nat):Int) by omega,
        show -3-((2*i+1:Nat):Int) = -4-2*(i:Int) by omega] at e
    have d := cut (2*(i+1)) _ e
    rw [show -4-((2*(i+1):Nat):Int) = -4-2*((i+1:Nat):Int) by omega,
        show -6-((2*(i+1):Nat):Int) = -4-2*((i+2:Nat):Int) by omega] at d
    simp only [sampled, show T+2*(n+1) = t+2 by unfold t; omega]
    exact d

def Bounded (x : History) : Prop :=
  ∀ t, ∃ M : Nat, ∀ i : Nat, M < i → x t (-(i:Int)) = false

theorem no_five {x : History} (law : Band x) (s3 : Site x (-3)) (finite : Bounded x)
    (T : Nat) (far : Tail90 x T) (black : x T 0 = true)
    (a : ∀ s, T ≤ s → Flip x s) : False := by
  have on (n : Nat) : x (T+2*n) 0 = true := by
    induction n with
    | zero => exact black
    | succ n ih =>
      rw [show T+2*(n+1) = T+2*n+1+1 by omega,a _ (by omega),a _ (by omega),ih]
      rfl
  have d (n : Nat) : sampled x T n 0 = true :=
    black_gate law (on n) (fun s hs _ => a _ (by omega))
  obtain ⟨M,w⟩ := finite T
  have start (i : Nat) (l : M < i) : sampled x T 0 i = false := by
    cases i with
    | zero => omega
    | succ i =>
      rw [sampled,show -4-2*(i:Int) = -((4+2*i:Nat):Int) by omega]
      exact w _ (by omega)
  let k := 2*(M+3)+1
  let n := 2^k
  have hi : M+2 < n := by
    have big : k < 2^k := Nat.lt_two_pow_self
    unfold n; unfold k at *; omega
  have zero (i : Nat) (l : n ≤ i) (r : i ≤ n+1) : x (T+2*i+1) (-3) = false := by
    have h := plateau (sample_step s3 far) start k i 0 (fun s _ _ => d s)
      (by unfold n at l; omega) (by rw [Nat.pow_succ]; unfold n at *; omega)
    have z : x (T+2*i) (-4) = true := h.trans (odd_on (M+3))
    have e : x (T+2*i+1) (-3) = xor (x (T+2*i) (-4)) (ThreeGate x (T+2*i)) := s3 _
    rw [e, z, show ThreeGate x (T+2*i) = true from d i]; rfl
  have hit (i : Nat) (l : n ≤ i) (r : i ≤ n+1) : x (T+2*i+2) (-2) = true := by
    have m := third (t := T+2*i+1) law (a _ (by omega)) (a _ (by omega))
    rw [zero i l r] at m
    exact (show ∀ b : Bool, false = (!b) → b = true by decide) _ m
  apply spacing law (T+2*n+2) (fun s l _ => a s (by omega)) (hit n (by omega) (by omega))
  rw [show T+2*n+2+2=T+2*(n+1)+2 by omega]
  exact hit _ (by omega) (by omega)

/-- Both settings of the fourth switch. Only Rule 90 is assumed strictly
to the left of site -4. No white or periodic initial east is required. -/
theorem no_six {x : History} (law : Band x) (s3 : Site x (-3))
    (s4 : Site x (-4) ∨ ∀ t, x (t+1) (-4) = xor (x t (-5)) (x t (-3)))
    (far : ∀ t i : Nat, x (t+1) (-5-(i:Int)) = xor (x t (-6-(i:Int))) (x t (-4-(i:Int))))
    (finite : Bounded x) : ¬ ∃ A, ∀ t, A ≤ t → Flip x t := by
  rintro ⟨A,h⟩
  obtain ⟨T,late,black⟩ : ∃ T, A ≤ T ∧ x T 0 = true := by
    cases e : x A 0 with
    | true => exact ⟨A,(Nat.le_refl A),e⟩
    | false => exact ⟨A+1,by omega,by rw [h A (Nat.le_refl A),e]; rfl⟩
  apply no_five law s3 finite T _ black (fun s l => h s (by omega))
  intro t ht i
  cases i with
  | zero =>
    rcases s4 with a|b
    · exact inactive_fourth law s3 a (fun s l _ => h s (by omega))
    · exact b t
  | succ i =>
    rw [show -4-((i+1:Nat):Int) = -5-(i:Int) by omega,
        show -5-((i+1:Nat):Int) = -6-(i:Int) by omega,
        show -3-((i+1:Nat):Int) = -4-(i:Int) by omega]
    exact far t i

end Dial
end

/-! ## Mirror -/
section
open Ruliology.CellularAutomata Rule30Jen Dial
namespace Mirror
set_option autoImplicit false

/-- At depth four we use the local mechanism of WallCutThresholds.theta_drop4_golden.
    This version only needs a finite interval of flips and four specified equations. -/
theorem cut {x : History} (law : Band x) (s3 : Site x (-3)) (s4 : Site x (-4))
    {t : Nat} (h : ∀ s, t ≤ s → s ≤ t+5 → Flip x s)
    (a : x t (-4) = true) :
    x t (-3) = true ∧ x (t+1) (-4) = false ∧ x t (-5) = true := by
  have expose3 (u : Nat) (l : t ≤ u) (r : u ≤ t+1) (v : x u (-4) = true) :
      x u (-3) = true := by
    have e : rule (x u (-5)) (x u (-4)) (x u (-3)) = xor (x u (-5)) (x u (-3)) :=
      (s4 u).symm.trans (inactive_fourth law s3 s4 (fun j jl jr => h j (by omega) (by omega)))
    rw [v] at e
    exact (show ∀ a b : Bool, rule a true b = xor a b → b = true by decide) _ _ e
  have v := expose3 t (by omega) (by omega) a
  have m : x (t+1) (-3) = rule (x t (-4)) (x t (-3)) (x t (-2)) := s3 t
  rw [a,v] at m
  have n : x (t+1) (-4) = false := by
    cases e : x (t+1) (-4) with
    | false => rfl
    | true =>
      have z := expose3 (t+1) (by omega) (by omega) e
      rw [z] at m; contradiction
  have r := inactive_fourth law s3 s4 (t:=t) (fun j jl jr => h j jl (by omega))
  rw [n,v] at r
  exact ⟨v,n,(show ∀ b : Bool, false = xor b true → b = true by decide) _ r⟩

theorem wall {x : History} (law : Band x) (s3 : Site x (-3)) (s4 : Site x (-4))
    (s5 : Site x (-5)) {t : Nat} (h : ∀ s, t ≤ s → s ≤ t+5 → Flip x s) :
    x (t+1) (-5) = xor (x t (-6)) (x t (-5)) := by
  have m : x (t+1) (-5) = rule (x t (-6)) (x t (-5)) (x t (-4)) := s5 t
  rw [m]
  cases e : x t (-4) with
  | true => rw [(cut law s3 s4 h e).2.2]; rfl
  | false => cases x t (-5) <;> rfl

/-- Four consecutive zeros at -5 are impossible in the interior of an alternating window. -/
theorem active {x : History} (law : Band x) (s3 : Site x (-3)) (s4 : Site x (-4))
    (t : Nat) (h : ∀ s, t ≤ s → s ≤ t+8 → Flip x s) :
    ∃ j, j ≤ 3 ∧ x (t+j) (-5) = true := by
  classical
  apply Classical.byContradiction
  intro none
  have zero (j : Nat) (l : t ≤ j) (r : j ≤ t+3) : x j (-5) = false := by
    cases e : x j (-5) with
    | false => rfl
    | true => exact False.elim (none ⟨j-t,by omega,by rw [show t+(j-t)=j by omega,e]⟩)
  have fourth (j : Nat) (l : t ≤ j) (r : j ≤ t+3) : x j (-4) = false := by
    cases e : x j (-4) with
    | false => rfl
    | true =>
      have b := (cut law s3 s4 (fun s sl sr => h s (by omega) (by omega)) e).2.2
      rw [zero j l r] at b; contradiction
  have u (j : Nat) (l : t ≤ j) (r : j ≤ t+2) : x (j+1) (-2) = true := by
    have b := inactive_fourth law s3 s4 (t:=j) (fun s sl sr => h s (by omega) (by omega))
    rw [fourth _ (by omega) (by omega), zero j l (by omega),
        third law (h j l (by omega)) (h _ (by omega) (by omega))] at b
    exact (show ∀ z : Bool, false = xor false (!z) → z = true by decide) _ b
  exact spacing law (t+1) (fun s sl sr => h s (by omega) (by omega))
    (u t (by omega) (by omega)) (u (t+2) (by omega) (by omega))

/-- Reflect at the half-integer between -4 and -5, duplicating the head. -/
def pos (i : Int) : Int := if i < 0 then -4+i else -5-i
def view (x : History) (t : Nat) (i : Int) := x t (pos i)

/-- The excess over the reflected Rule 90 evolution, measured at the input tick. -/
def source (x : History) (t : Nat) (i : Int) :=
  xor (view x (t+1) i) (xor (view x t (i-1)) (view x t (i+1)))

/-- On the alternating window there is no source at either copy of the head. -/
theorem quiet {x : History} (law : Band x) (s3 : Site x (-3)) (s4 : Site x (-4))
    (s5 : Site x (-5)) {t : Nat} (h : ∀ s, t ≤ s → s ≤ t+5 → Flip x s)
    (i : Int) (near : i = 0 ∨ i = -1) : source x t i = false := by
  have e := wall law s3 s4 s5 h
  rcases near with rfl|rfl
  · change xor (x (t+1) (-5)) (xor (x t (-5)) (x t (-6))) = false
    rw [e,Bool.xor_comm (x t (-5)),Bool.xor_self]
  · change xor (x (t+1) (-5)) (xor (x t (-6)) (x t (-5))) = false
    rw [e,Bool.xor_self]

/-- A physical source in the nonlinear western bulk is a black-to-white edge. -/
theorem bulk (x : History) (t : Nat) (i : Int) (far : i ≠ 0 ∧ i ≠ -1) :
    source x t i = xor (x (t+1) (pos i)) (xor (x t (pos i-1)) (x t (pos i+1))) := by
  unfold source view
  by_cases l : i < 0
  · rw [show pos (i-1)=pos i-1 by unfold pos; split <;> omega,
        show pos (i+1)=pos i+1 by unfold pos; split <;> omega]
  · rw [show pos (i-1)=pos i+1 by unfold pos; split <;> omega,
        show pos (i+1)=pos i-1 by unfold pos; split <;> omega,Bool.xor_comm (x t (pos i+1))]

theorem dot_source (t : Nat) (i : Int) (far : i ≠ 0 ∧ i ≠ -1) :
    pos i ≤ -6 ∧ source cell t i = (cell t (pos i) && !(cell t (pos i+1))) := by
  constructor
  · unfold pos; split <;> omega
  rw [bulk cell t i far,cell]
  exact (show ∀ a b c : Bool, xor (rule a b c) (xor a c) = (b && !c) by decide) _ _ _


/-- Purely from distant sources. There are three recursive subtriangles at each level.
    The two copies of the head are deliberately removed. -/
def parity (x : History) : Nat → Nat → Int → Bool
  | 0, t, i => if i = 0 ∨ i = -1 then false else source x t i
  | k+1, t, i => xor (parity x k (t+2^k) i)
      (xor (parity x k t (i-((2^k:Nat):Int))) (parity x k t (i+((2^k:Nat):Int))))

theorem jump (x : History) (k t : Nat) (i : Int)
    (h : ∀ u, t ≤ u → u < t+2^k → ∀ b : Int, b = 0 ∨ b = -1 → source x u b = false) :
    view x (t+2^k) i = xor (parity x k t i)
      (xor (view x t (i-((2^k:Nat):Int))) (view x t (i+((2^k:Nat):Int)))) := by
  induction k generalizing t i with
  | zero =>
    have e : parity x 0 t i = source x t i := by
      rw [parity]
      split
      · exact (h t (by omega) (by simp) i (by assumption)).symm
      · rfl
    rw [e,source,Nat.pow_zero]
    exact (show ∀ a b : Bool, a = xor (xor a b) b by decide) _ _
  | succ k ih =>
    have b : 2^(k+1) = 2^k + 2^k := by rw [Nat.pow_succ]; omega
    let d : Int := ((2^k:Nat):Int)
    have later := ih (t+2^k) i (fun u l r => h u (by omega) (by omega))
    have left := ih t (i-d) (fun u l r => h u l (by omega))
    have right := ih t (i+d) (fun u l r => h u l (by omega))
    rw [b, ← Nat.add_assoc, later, parity]
    change xor (parity x k (t+2^k) i) (xor (view x (t+2^k) (i-d)) (view x (t+2^k) (i+d))) = _
    rw [left,right,show i-d+d=i by omega, show i+d-d=i by omega,
      show i-((2^k+2^k:Nat):Int)=i-d-d by unfold d; omega,
      show i+((2^k+2^k:Nat):Int)=i+d+d by unfold d; omega]
    exact (show ∀ a b c d e f : Bool,
      xor a (xor (xor b (xor d e)) (xor c (xor e f))) =
      xor (xor a (xor b c)) (xor d f) by decide) _ _ _ _ _ _

/-- Finite version. Only four starting rows need a white exterior at the two feet. -/
theorem necessary {x : History} (law : Band x) (s3 : Site x (-3)) (s4 : Site x (-4))
    (s5 : Site x (-5)) (T k : Nat)
    (h : ∀ s, T ≤ s → s ≤ T+2^k+8 → Flip x s)
    (feet : ∀ j, j ≤ 3 → ∀ r : Int, r ≤ -4-((2^k:Nat):Int) → x (T+j) r = false) :
    ∃ j, j ≤ 3 ∧ parity x k (T+j) 0 = true := by
  have positive : 0 < 2^k := Nat.two_pow_pos _
  obtain ⟨j,l,on⟩ := active law s3 s4 (T+2^k) (fun s sl sr => h s (by omega) sr)
  have e := jump x k (T+j) 0 (fun u ul ur => quiet law s3 s4 s5
    (t:=u) (fun s sl sr => h s (by omega) (by omega)))
  have outside (i : Int) (lo : i ≤ -((2^k:Nat):Int) ∨ ((2^k:Nat):Int) ≤ i) :
      view x (T+j) i = false := by
    apply feet j l
    unfold pos; split <;> omega
  rw [outside _ (by omega), outside _ (by omega), Bool.xor_false,Bool.xor_false] at e
  refine ⟨j,l,e.symm.trans ?_⟩
  rw [show T+j+2^k=T+2^k+j by omega]
  exact on

/-- Genuine single-dot assertion at every scale big enough for this onset.
    The source sum omits -5 and every site closer to the center. -/
theorem dot_bulk (T k : Nat) (large : T ≤ 2^k)
    (h : ∀ s, T ≤ s → s ≤ T+2^k+8 → Flip cell s) :
    ∃ j, j ≤ 3 ∧ parity cell k (T+j) 0 = true :=
  necessary dot_band (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) T k h
    (fun j l r lo => cell_eq_false_of_lt _ _ (by omega))

def Outside90 (x : History) : Prop := ∀ t (r : Int), r ≤ -6 →
  x (t+1) r = xor (x t (r-1)) (x t (r+1))

theorem empty {x : History} (tail : Outside90 x) (k t : Nat) (i : Int) :
    parity x k t i = false := by
  induction k generalizing t i with
  | zero =>
    rw [parity]
    split
    · rfl
    · rename_i n
      rw [bulk x t i (by omega),tail t (pos i) (by unfold pos; split <;> omega),Bool.xor_self]
  | succ k ih => rw [parity, ih, ih, ih]; rfl

/-- Rule 90 strictly west of -5 and an arbitrary finite western start.
    No constraint on sites at +2 or farther east. -/
theorem no_seven {x : History} (law : Band x) (s3 : Site x (-3)) (s4 : Site x (-4))
    (s5 : Site x (-5)) (tail : Outside90 x) (M : Nat)
    (finite : ∀ r : Int, r < -(M:Int) → x 0 r = false) :
    ¬ ∃ T, ∀ t, T ≤ t → Flip x t := by
  have support (t : Nat) (i : Int) (off : i < -((M+5+t:Nat):Int)) : x t i = false := by
    induction t generalizing i with
    | zero => exact finite i (by omega)
    | succ t ih =>
      rw [tail t i (by omega), ih _ (by omega), ih _ (by omega)]; rfl
  rintro ⟨T,h⟩
  let k := M+5+T
  have big : M+5+T < 2^k := Nat.lt_two_pow_self
  obtain ⟨j,_,odd⟩ := necessary law s3 s4 s5 T k (fun s sl _ => h s sl)
    (fun j l r lo => support _ _ (by omega))
  rw [empty tail] at odd
  contradiction


/-- A concrete family starting from the single black dot. -/
def run (r : Nat) : History
  | 0, i => decide (i = 0)
  | t+1, i => if i < -(r:Int) then xor (run r t (i-1)) (run r t (i+1))
      else rule (run r t (i-1)) (run r t i) (run r t (i+1))

theorem outside_run (r t : Nat) (i : Int) (hi : i < -(t:Int)) : run r t i = false := by
  induction t generalizing i with
  | zero => simp [run]; omega
  | succ t ih =>
    rw [run, ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    split <;> rfl

theorem dial_singleton (r : Nat) (lo : 2 ≤ r) (hi : r ≤ 5) :
    ¬ ∃ T, ∀ t, T ≤ t → Flip (run r) t := by
  have activeSite (i : Int) (l : -(r:Int) ≤ i) : Site (run r) i := by
    intro t
    rw [run,ite_eq_right (by omega)]
  have linearSite (t : Nat) (i : Int) (l : i < -(r:Int)) :
      run r (t+1) i = xor (run r t (i-1)) (run r t (i+1)) := by
    rw [run,ite_eq_left l]
  have b : Band (run r) := fun t =>
    ⟨activeSite (-2) (by omega) t,activeSite (-1) (by omega) t,
      activeSite 0 (by omega) t,activeSite 1 (by omega) t⟩
  by_cases two : r = 2
  · apply no_alternation b (M:=0)
    · intro t i
      rw [linearSite t _ (by omega), show -3-(i:Int)-1 = -4-(i:Int) by omega,
          show -3-(i:Int)+1 = -2-(i:Int) by omega]
    · intro i l
      cases i with
      | zero => omega
      | succ i => exact outside_run r 0 (-2-(i:Int)) (by omega)
  have s3 := activeSite (-3) (by omega)
  by_cases five : r = 5
  · exact no_seven b s3 (activeSite _ (by omega)) (activeSite _ (by omega))
      (fun t i l => linearSite t i (by omega)) 0 (outside_run r 0)
  apply no_six b s3
  · by_cases three : r = 3
    · exact .inr (fun t => linearSite t (-4) (by omega))
    · exact .inl (activeSite _ (by omega))
  · intro t i
    rw [linearSite t _ (by omega),show -5-(i:Int)-1 = -6-(i:Int) by omega,
        show -5-(i:Int)+1 = -4-(i:Int) by omega]
  · exact fun t => ⟨t,fun i l => outside_run r t _ (by omega)⟩

end Mirror
end

/-! ## Distance -/
section
open Ruliology.CellularAutomata Rule30Jen
namespace Mirror
set_option autoImplicit false

/-- Known two-black tip, in the coordinates of this comparison. -/
theorem inner (n : Nat) : cell (n+1) (-(n:Int)) = true := by
  rw [cell, cell_eq_false_of_lt n _ (by omega), cell_left_edge]
  rfl

theorem thirdWhite (n : Nat) : cell (n+2) (-(n:Int)) = false := by
  rw [cell, show -(n:Int)-1 = -((n+1:Nat):Int) by omega,cell_left_edge,inner]
  rfl

/-- The two entire tapes agree through age r+2. At age r+1 the only
    possible early western source is masked by the second black cell. -/
theorem early (r t : Nat) (le : t ≤ r+2) (i : Int) : run r t i = cell t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have h := ih (by omega)
    rw [run,cell,h,h,h]
    split
    · rename_i hi
      by_cases off : i < -(t:Int)
      · rw [cell_eq_false_of_lt _ _ off]; rfl
      have eq : t = r+1 := by omega
      subst t
      rw [show i+1 = -(r:Int) by omega,inner]
      exact (show ∀ a b : Bool, xor a true = rule a b true by decide) _ _
    · rfl

/-- The influence front of the first nonzero source. -/
theorem front (r n : Nat) :
    let b : Int := -(r:Int)-1+n
    let t := r+3+n
    run r t b ≠ cell t b ∧ ∀ i : Int, b < i → run r t i = cell t i := by
  dsimp only
  induction n with
  | zero =>
    simp only [Nat.add_zero,Int.ofNat_zero,Int.add_zero]
    have h := early r (r+2) (by omega)
    constructor
    · rw [run, ite_eq_left (by omega),cell,h,h,
          show -(r:Int)-1 = -((r+1:Nat):Int) by omega,
          show -((r+1:Nat):Int)+1 = -(r:Int) by omega,
          inner (r+1),thirdWhite r]
      exact (show ∀ a : Bool, xor a false ≠ rule a true false by decide) _
    · intro i hi
      rw [run,ite_eq_right (by omega),cell,h,h,h]
  | succ n ih =>
    let b : Int := -(r:Int)-1+n
    rw [show r+3+(n+1)=r+3+n+1 by omega, show -(r:Int)-1+((n+1:Nat):Int) = b+1 by omega]
    constructor
    · rw [run,ite_eq_right (by omega),cell,show b+1-1=b by omega,
          ih.2 (b+1) (by omega), ih.2 (b+1+1) (by omega)]
      exact (show ∀ a b c d : Bool, a ≠ b → rule a c d ≠ rule b c d by decide) _ _ _ _ ih.1
    · intro i hi
      rw [run,ite_eq_right (by omega),cell,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]

/-- Exact first disagreement, from the actual dot, at every dial depth. -/
theorem first_difference (r : Nat) :
    (∀ t, t < 2*r+4 → run r t 0 = cell t 0) ∧ run r (2*r+4) 0 ≠ cell (2*r+4) 0 := by
  constructor
  · intro t lt
    by_cases h : t ≤ r+2
    · exact early r t h 0
    have e := (front r (t-(r+3))).2 0 (by omega)
    rwa [show r+3+(t-(r+3))=t by omega] at e
  · have e := (front r (r+1)).1
    rwa [show r+3+(r+1)=2*r+4 by omega, show -(r:Int)-1+((r+1:Nat):Int)=0 by omega] at e

end Mirror
end

/-! ## Transfer -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
namespace Transfer
set_option autoImplicit false

abbrev limitAt (r : Nat) := 2*r+4
def Seen (x : Nat → Bool) (T p b : Nat) : Prop :=
  ∃ t, T ≤ t ∧ t+p < b ∧ x (t+p) ≠ x t

def test (r : Nat) (t : Nat) : Bool := Mirror.run r t 0

/-- Exactly what the hybrid can certify before its first disagreement. -/
theorem exact_window (T p r : Nat) :
    Seen (test r) T p (limitAt r) ↔ Seen center T p (limitAt r) := by
  have eq : ∀ t, t < limitAt r → test r t = center t := (Mirror.first_difference r).1
  constructor <;> rintro ⟨t,lo,hi,d⟩ <;> refine ⟨t,lo,hi,?_⟩
  · rwa [eq _ hi,eq _ (by omega)] at d
  · rwa [eq _ hi,eq _ (by omega)]

def Early : Prop := ∀ T p : Nat, 0 < p → ∃ r, Seen (test r) T p (limitAt r)

/-- This statement has full prize strength in both directions. -/
theorem exact_strength : Early ↔ Problem1 := by
  constructor
  · rintro h ⟨T,p,hp,hh⟩
    obtain ⟨r,w⟩ := h T p hp
    obtain ⟨t,lo,_,d⟩ := (exact_window T p r).mp w
    exact d (hh t lo)
  · intro h T p hp
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨T,p,hp,?_⟩
    intro t lo
    apply Classical.byContradiction
    intro d
    exact no ⟨t+p,(exact_window _ _ _).mpr ⟨t,lo,by unfold limitAt; omega,d⟩⟩

/-- Permit even one extra date and a weaker test fires for every clock,
    whether or not that clock is compatible with the true center. -/
theorem at_edge (r p t : Nat) (hp : 0 < p) (time : t+p = limitAt r) :
    test r (t+p) ≠ test r t ↔ center (t+p) = center t := by
  have eq : test r t = center t := (Mirror.first_difference r).1 t (by unfold limitAt at time; omega)
  have ne : test r (t+p) ≠ center (t+p) := by rw [time]; exact (Mirror.first_difference r).2
  rw [eq]
  exact (show ∀ a b c : Bool, a ≠ b → (a ≠ c ↔ b = c) by decide) _ _ _ ne

theorem paired_edge (r p t : Nat) (hp : 0 < p) (time : t+p = limitAt r) :
    (test r (t+p) ≠ test r t ↔ test (r+1) (t+p) = test (r+1) t) := by
  have e : ∀ j, j < limitAt (r+1) → test (r+1) j = center j := (Mirror.first_difference _).1
  rw [at_edge r p t hp time, e _ (by unfold limitAt at *; omega),e _ (by unfold limitAt at *; omega)]

theorem false_positive (T p r : Nat) (hp : 0 < p) (fits : T+p ≤ limitAt r)
    (clock : ∀ t, T ≤ t → center (t+p) = center t) :
    ¬ Seen (test r) T p (limitAt r) ∧ Seen (test r) T p (limitAt r + 1) := by
  constructor
  · intro d
    obtain ⟨t,lo,_,ne⟩ := (exact_window _ _ _).mp d
    exact ne (clock t lo)
  · refine ⟨limitAt r - p,by omega,by omega,?_⟩
    exact (at_edge _ _ _ hp (by omega)).mpr (clock _ (by omega))

/-- Public constant-column result gives strict witnesses at every onset for lag 1. -/
theorem unit (T : Nat) : ∃ r, Seen (test r) T 1 (limitAt r) := by
  apply Classical.byContradiction
  intro no
  apply no_column_eventually_constant 0
  refine ⟨T, center T, ?_⟩
  intro t lo
  change center t = center T
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction n with
  | zero => rfl
  | succ n ih =>
    let i := T+n
    have hi : T ≤ i := by unfold i; omega
    have eq : center (i+1) = center i := by
      apply Classical.byContradiction
      intro d
      exact no ⟨i,(exact_window _ _ _).mpr ⟨i,hi,by unfold limitAt; omega,d⟩⟩
    exact eq.trans (ih hi)

/-- Only two black inputs from beyond the strip can appear in this time cone. -/
theorem seam (r s : Nat) (early : s ≤ r+2) :
    Mirror.run r s (-(r:Int)-1) = decide (r+1 ≤ s) := by
  rw [Mirror.early r s early]
  by_cases b : r+1 ≤ s
  · rw [decide_eq_true b]
    rcases (show s = r+1 ∨ s = r+2 by omega) with h|h
    · subst s
      rw [show -(r:Int)-1 = -((r+1:Nat):Int) by omega,cell_left_edge]
    · subst s
      rw [show -(r:Int)-1 = -((r+1:Nat):Int) by omega,Mirror.inner (r+1)]
  · rw [decide_eq_false b,cell_eq_false_of_lt _ _ (by omega)]

/-- Any exterior computation can be discarded. The two black boundary
    inputs and initial half-row suffice on the same strictly open interval. -/
theorem strip (r : Nat) (x : Dial.History)
    (init : ∀ i : Int, -(r:Int) ≤ i → x 0 i = decide (i = 0))
    (inside : ∀ t (i : Int), -(r:Int) ≤ i →
        x (t+1) i = rule (x t (i-1)) (x t i) (x t (i+1)))
    (data : ∀ s, s ≤ r+2 → x s (-(r:Int)-1) = decide (r+1 ≤ s))
    (t : Nat) (i : Int) (inward : -(r:Int) ≤ i) (time : (t:Int)-i < ↑(limitAt r)) :
    x t i = Mirror.run r t i := by
  induction t generalizing i with
  | zero => rw [init _ inward, Mirror.run]
  | succ t ih =>
    have left : x t (i-1) = Mirror.run r t (i-1) := by
      by_cases ok : -(r:Int) ≤ i-1
      · exact ih _ ok (by omega)
      have a : t ≤ r+2 := by unfold limitAt at time; omega
      rw [show i-1 = -(r:Int)-1 by omega, data _ a, seam r t a]
    rw [inside t i inward,Mirror.run,ite_eq_right (by omega),left,
      ih i inward (by omega),ih (i+1) (by omega) (by omega)]

/-- Local inputs of every western Rule 90 update which can reach the
    center strictly before the cutoff. The rule tables agree on all three. -/
theorem outside_inputs (r t d : Nat) (far : r < d) (can : t+1+d < limitAt r) :
    let x := Mirror.run r t
    let i := -(d:Int)
    x (i-1) = false ∧
      ((x i = false ∧ x (i+1) = false) ∨
       (x i = false ∧ x (i+1) = true) ∨
       (x i = true ∧ x (i+1) = true)) := by
  unfold limitAt at can
  dsimp only
  have e := Mirror.early r t (by omega)
  rw [e,e,e,cell_eq_false_of_lt _ _ (by omega)]
  refine ⟨rfl,?_⟩
  by_cases h : t < d
  · rw [cell_eq_false_of_lt _ _ (by omega)]
    cases cell t (-(d:Int)+1) <;> simp
  · have eq : t = r+1 := by omega
    have ad : d = r+1 := by omega
    subst d
    subst t
    rw [cell_left_edge,show -((r+1:Nat):Int)+1 = -(r:Int) by omega,Mirror.inner]
    exact .inr (.inr ⟨rfl,rfl⟩)

end Transfer
end

/-! ## Race -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
namespace Transfer
set_option autoImplicit false

/-- Record the end (later date) of the first failed comparison. -/
def First (f : Nat → Bool) (T p b : Nat) : Prop :=
  T+p ≤ b ∧ f b ≠ f (b-p) ∧ ¬ Seen f T p b

theorem once {f : Nat → Bool} {T p a b : Nat} (u : First f T p a)
    (v : First f T p b) : a = b := by
  have bound (i j : Nat) (a1 : First f T p i) (a2 : First f T p j) : i ≤ j := by
    have hi := a1.1
    have hj := a2.1
    apply Nat.le_of_not_gt
    intro h
    exact a1.2.2 ⟨j-p,by omega,by omega,by rw [Nat.sub_add_cancel (by omega : p ≤ j)]; exact a2.2.1⟩
  exact Nat.le_antisymm (bound _ _ u v) (bound _ _ v u)

/-- Having survived all strict comparisons forces opposite verdicts across
    this last comparison. Either the hybrid or the real center breaks here. -/
theorem boundary (T p r : Nat) (hp : 0 < p) (fit : T+p ≤ limitAt r) :
    First (test r) T p (limitAt r) ↔ ¬ Seen center T p (limitAt r + 1) := by
  have hp' : p ≤ limitAt r := by omega
  have endeq := at_edge r p (limitAt r-p) hp (by omega)
  rw [Nat.sub_add_cancel hp'] at endeq
  constructor
  · rintro ⟨_,ne,prior⟩ ⟨t,lo,hi,d⟩
    by_cases last : t+p=limitAt r
    · exact d (by rw [last,show t=limitAt r-p by omega]; exact endeq.mp ne)
    exact prior ((exact_window _ _ _).mpr ⟨t,lo,by omega,d⟩)
  · intro h
    refine ⟨fit,endeq.mpr ?_,?_⟩
    · apply Classical.byContradiction
      intro ne
      exact h ⟨limitAt r-p,by omega,by omega,by rwa [Nat.sub_add_cancel hp']⟩
    · intro d
      obtain ⟨t,l,q,ne⟩ := (exact_window _ _ _).mp d
      exact h ⟨t,l,by omega,ne⟩

/-- Even one deviation from the depth-dependent deadline suffices.
    No assumption of eventual failure of any hybrid is required. -/
theorem escape (T p r : Nat) (hp : 0 < p) (fit : T+p ≤ limitAt r) :
    ¬ First (test r) T p (limitAt r) ↔ Seen center T p (limitAt r + 1) := by
  rw [boundary T p r hp fit]
  exact Classical.not_not

theorem stabilize (T p r b : Nat) (within : b < limitAt r) :
    First (test r) T p b ↔ First center T p b := by
  have e : ∀ j, j < limitAt r → test r j = center j := (Mirror.first_difference r).1
  have u : Seen (test r) T p b ↔ Seen center T p b := by
    constructor <;> rintro ⟨t,l,h,d⟩ <;> refine ⟨t,l,h,?_⟩
    · rwa [e _ (by omega), e _ (by omega)] at d
    · rwa [e _ (by omega), e _ (by omega)]
  unfold First
  rw [e _ within,e _ (by omega),u]

/-- Two consecutive depths naming the same first break certify it. Even after
    the horizon of the shallow machine, false/false agreement cannot fool this test. -/
theorem two_depths (T p r b : Nat) (hp : 0 < p) (fit : T+p ≤ limitAt r)
    (x : First (test r) T p b) (y : First (test (r+1)) T p b) :
    b < limitAt r ∧ First center T p b := by
  have small : b < limitAt r := by
    apply Nat.lt_of_not_ge
    intro big
    by_cases atB : b = limitAt r
    · subst b
      have real := (stabilize T p (r+1) (limitAt r) (by unfold limitAt; omega)).mp y
      exact (boundary _ _ _ hp fit).mp x
        ⟨limitAt r-p,by omega,by omega,by rw [Nat.sub_add_cancel (by omega : p ≤ limitAt r)]; exact real.2.1⟩
    have prev : ¬ Seen center T p (limitAt r + 1) := by
      rintro ⟨t,l,h,d⟩
      have e : ∀ j, j < limitAt (r+1) → test (r+1) j = center j := (Mirror.first_difference _).1
      exact y.2.2 ⟨t,l,by omega,by rwa [e _ (by unfold limitAt at *; omega), e _ (by unfold limitAt at *; omega)]⟩
    exact atB (once x ((boundary _ _ _ hp fit).mpr prev))
  exact ⟨small, (stabilize _ _ _ _ small).mp x⟩

theorem moving_only (T p : Nat) (hp : 0 < p) :
    (∀ t, T ≤ t → center (t+p) = center t) ↔
    ∀ r, T+p ≤ limitAt r → First (test r) T p (limitAt r) := by
  constructor
  · intro all r fit
    apply (boundary _ _ _ hp fit).mpr
    rintro ⟨t,l,_,d⟩
    exact d (all t l)
  · intro h t l
    apply Classical.byContradiction
    intro d
    have fit : T+p ≤ limitAt (t+p) := by unfold limitAt; omega
    exact (boundary _ _ _ hp fit).mp (h _ fit) ⟨t,l,by unfold limitAt;omega,d⟩

/-- At any fixed clock, exactly one behavior is possible as depth increases.
    The hybrid first break eventually stabilizes at a real one, or it tracks
    the moving cutoff at every depth that can test the clock. -/
theorem dichotomy (T p : Nat) (hp : 0 < p) :
    ((∃ b, First center T p b ∧ ∀ r, b < limitAt r → First (test r) T p b) ∨
     (∀ r, T+p ≤ limitAt r → First (test r) T p (limitAt r))) := by
  classical
  by_cases fail : ∃ b, T+p ≤ b ∧ center b ≠ center (b-p)
  · obtain ⟨B,hB⟩ := fail
    have some (N : Nat) (h : T+p ≤ N ∧ center N ≠ center (N-p)) :
        ∃ b, First center T p b := by
      induction N using Nat.strongRecOn with
      | ind n ih =>
        by_cases prev : Seen center T p n
        · obtain ⟨t,l,s,d⟩ := prev
          exact ih (t+p) s ⟨by omega,by rwa [Nat.add_sub_cancel]⟩
        exact ⟨n,h.1,h.2,prev⟩
    obtain ⟨b,w⟩ := some B hB
    exact .inl ⟨b,w,fun r e => (stabilize _ _ _ _ e).mpr w⟩
  · apply Or.inr
    apply (moving_only _ _ hp).mp
    intro t ht
    apply Classical.byContradiction
    intro ne
    exact fail ⟨t+p,by omega,by rwa [Nat.add_sub_cancel]⟩

theorem criterion :
    Problem1 ↔ ∀ T p : Nat, 0 < p → ∃ r b, T+p ≤ limitAt r ∧
      First (test r) T p b ∧ First (test (r+1)) T p b := by
  constructor
  · intro h T p hp
    rcases dichotomy T p hp with ⟨b,w,all⟩|moving
    · have fit := w.1
      exact ⟨b,b,by unfold limitAt;omega,all _ (by unfold limitAt;omega),all _ (by unfold limitAt;omega)⟩
    · exact False.elim (h ⟨T,p,hp,(moving_only _ _ hp).mpr moving⟩)
  · intro h
    apply exact_strength.mp
    intro T p hp
    obtain ⟨r,b,fit,x,y⟩ := h T p hp
    have hi := (two_depths _ _ _ _ hp fit x y).1
    have lo := x.1
    exact ⟨r,b-p,by omega,by omega,by rw [Nat.sub_add_cancel (by omega : p ≤ b)];exact x.2.1⟩

/-- Fully computed, small and nonvacuous. -/
theorem illustrative :
    First (test 3) 4 4 10 ∧ First (test 4) 4 4 13 ∧
    First (test 5) 4 4 12 ∧ First (test 6) 4 4 12 ∧ First center 4 4 12 := by
  have check (f : Nat → Bool) (b : Nat) (bound : 8 ≤ b)
      (changed : f b ≠ f (b-4))
      (same : ∀ i : Fin b, 4 ≤ i.val → i.val+4 < b → f (i.val+4) = f i.val) :
      First f 4 4 b := by
    refine ⟨bound,changed,?_⟩
    rintro ⟨i,l,h,d⟩
    exact d (same ⟨i,by omega⟩ l h)
  exact ⟨check (test 3) 10 (by decide) (by decide) (by decide),
         check (test 4) 13 (by decide) (by decide) (by decide),
         check (test 5) 12 (by decide) (by decide) (by decide),
         check (test 6) 12 (by decide) (by decide) (by decide),
         check center 12 (by decide) (by decide) (by decide)⟩

end Transfer
end

/-! ## Control -/
section
open Ruliology.CellularAutomata Rule30Jen Transfer
namespace Control
set_option autoImplicit false

/-- Rule 90 from one dot, on the whole line. -/
def pulse : Nat → Int → Bool
  | 0, i => decide (i = 0)
  | t+1, i => xor (pulse t (i-1)) (pulse t (i+1))

theorem symmetric (t : Nat) (i : Int) : pulse t (-i) = pulse t i := by
  induction t generalizing i with
  | zero => simp [pulse]
  | succ t ih =>
    rw [pulse,pulse,show -i-1 = -(i+1) by omega,show -i+1 = -(i-1) by omega,
        ih,ih,Bool.xor_comm]

theorem off (t : Nat) (i : Int) (hi : (t:Int) < i ∨ i < -(t:Int)) : pulse t i = false := by
  induction t generalizing i with
  | zero => simp [pulse,show i ≠ 0 by omega]
  | succ t ih => rw [pulse,ih _ (by omega),ih _ (by omega)]; rfl

theorem edge (t : Nat) : pulse t t = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pulse,show ((t+1:Nat):Int)-1 = (t:Int) by omega,ih,off t _ (by omega)]
    rfl

theorem blank (t : Nat) (pos : 0 < t) : pulse t 0 = false := by
  obtain ⟨u,rfl⟩ : ∃ u, t=u+1 := ⟨t-1,by omega⟩
  rw [pulse,show (0:Int)-1 = -((0:Int)+1) by omega,symmetric,Bool.xor_self]

/-- Image solution on the right of a single blocking cell.
    It is defined on all of spacetime, including the actual far west. -/
def row (r t : Nat) (i : Int) : Bool :=
  if i ≤ -(r:Int)-2 then false else xor (pulse t i) (pulse t (i+(limitAt r:Int)))

theorem image (r t : Nat) (i : Int) (h : -(r:Int)-2 ≤ i) :
    row r t i = xor (pulse t i) (pulse t (i+(limitAt r:Int))) := by
  unfold row
  split
  · rw [show i+(limitAt r:Int) = -i by unfold limitAt; omega, symmetric, Bool.xor_self]
  · rfl

theorem singleton (r : Nat) (i : Int) : row r 0 i = decide (i=0) := by
  unfold row
  split
  · exact (decide_eq_false (show i ≠ 0 by omega)).symm
  · rw [off 0 (i+(limitAt r:Int)) (by unfold limitAt; omega),Bool.xor_false]
    rfl

/-- A fixed, time-independent rule at every site. Only one cell copies its
    left input. All other cells use Rule 90. Both rules are left permutive. -/
theorem evolves (r t : Nat) (i : Int) :
    row r (t+1) i = if i = -(r:Int)-2 then row r t (i-1)
    else xor (row r t (i-1)) (row r t (i+1)) := by
  by_cases b : i = -(r:Int)-2
  · rw [ite_eq_left b,row,ite_eq_left (by omega),row,ite_eq_left (by omega)]
  rw [ite_eq_right b]
  by_cases l : i < -(r:Int)-2
  · rw [row,ite_eq_left (by omega),row,ite_eq_left (by omega),row,ite_eq_left (by omega)]
    rfl
  rw [image _ _ _ (by omega),image r t (i-1) (by omega),image r t (i+1) (by omega),
      pulse,pulse,show i+(limitAt r:Int)-1 = i-1+(limitAt r:Int) by omega,
      show i+(limitAt r:Int)+1 = i+1+(limitAt r:Int) by omega]
  exact (show ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) by decide) _ _ _ _

theorem cutoff (r : Nat) :
    (∀ t, t < limitAt r → row r t 0 = pulse t 0) ∧ row r (limitAt r) 0 ≠ pulse (limitAt r) 0 := by
  constructor
  · intro t hi
    rw [image _ _ _ (by omega),Int.zero_add,off t (limitAt r) (by omega), Bool.xor_false]
  · rw [image _ _ _ (by omega),Int.zero_add,edge]
    exact (show ∀ b : Bool, xor b true ≠ b by decide) _

/-- The control fails to transfer for every positive onset, period and depth. -/
theorem never_early (T p r : Nat) (late : 0 < T) :
    ¬ Seen (fun t => row r t 0) T p (limitAt r) := by
  rintro ⟨t,lo,hi,d⟩
  apply d
  dsimp only
  rw [(cutoff r).1 (t+p) hi,(cutoff r).1 t (by omega),
                  blank _ (by omega),blank _ (by omega)]

theorem breaks_exactly (T p r : Nat) (late : 0 < T) (hp : 0 < p) (fit : T+p ≤ limitAt r) :
    ¬ Seen (fun t => row r t 0) T p (limitAt r) ∧
    Seen (fun t => row r t 0) T p (limitAt r+1) := by
  refine ⟨never_early _ _ _ late, limitAt r - p,by omega,by omega,?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : p ≤ limitAt r), (cutoff r).1 (limitAt r-p) (by omega)]
  have h := (cutoff r).2
  rw [blank _ (by omega)] at h
  rwa [blank _ (by omega)]

theorem jump (n t : Nat) (i : Int) :
    pulse (t+2^n) i = xor (pulse t (i-((2^n:Nat):Int))) (pulse t (i+((2^n:Nat):Int))) := by
  induction n generalizing t i with
  | zero => rw [Nat.pow_zero,pulse]; rfl
  | succ n ih =>
    let h : Int := ((2^n:Nat):Int)
    have e : 2^(n+1) = 2^n+2^n := by rw [Nat.pow_succ]; omega
    rw [e,← Nat.add_assoc,ih,ih,ih]
    change xor (xor (pulse t (i-h-h)) (pulse t (i-h+h)))
      (xor (pulse t (i+h-h)) (pulse t (i+h+h))) = _
    rw [show i-h+h=i by omega,show i+h-h=i by omega,
        show i-((2^n+2^n:Nat):Int) = i-h-h by omega,
        show i+((2^n+2^n:Nat):Int) = i+h+h by omega]
    exact (show ∀ a b c : Bool, xor (xor a b) (xor b c) = xor a c by decide) _ _ _

theorem on_before (n k : Nat) (hk : 0 < k) (large : k ≤ 2^n) :
    pulse (2^n-k+2^n) k = true := by
  rw [jump,off (2^n-k) ((k:Int)+((2^n:Nat):Int)) (by omega),
      show (k:Int)-((2^n:Nat):Int) = -((2^n-k:Nat):Int) by omega,
      symmetric,edge,Bool.xor_false]

theorem off_after (n k s : Nat) (small : k+s < 2^n) :
    pulse (s+2^n) k = false := by
  rw [jump,off s _ (by omega),off s _ (by omega)]
  rfl

/-- Every finite-depth machine in this family has an aperiodic center. -/
theorem aperiodic (r : Nat) : ¬ EventuallyPeriodic (fun t => row r t 0) := by
  rintro ⟨T,p,hp,period⟩
  let k := limitAt r
  have hk : 0 < k := by unfold k limitAt; omega
  let n := T+k*p+k
  have high : T+k*p+k < 2^n := Nat.lt_two_pow_self
  let t := 2^n-k+2^n
  have t0 : T ≤ t := by unfold t; omega
  have one := on_before n k hk (by omega)
  have delta : k ≤ k*p := by exact Nat.le_mul_of_pos_right k hp
  have nil := off_after (n+1) k (k*p-k) (by rw [Nat.pow_succ]; omega)
  rw [show k*p-k+2^(n+1)=t+k*p by rw [Nat.pow_succ]; unfold t; omega] at nil
  have same := periodic_mul (f:=fun s => row r s 0) (P:=p) period k t t0
  have see (s : Nat) (hs : 0 < s) : row r s 0 = pulse s k := by
    rw [image _ _ _ (by omega),Int.zero_add,blank _ hs,Bool.false_xor]
  rw [see _ (by unfold t; omega),see _ (by unfold t; omega),nil] at same
  exact Bool.false_ne_true (same.trans one)

/-- Sharp obstruction to a limit argument. Even with one dot, a mirror
    implemented by a local left-permutive rule, the exact cutoff and every
    finite center aperiodic, the center in the limit is eventually white. -/
theorem counterfamily :
    EventuallyPeriodic (fun t => pulse t 0) ∧
    (∀ r, (∀ i, row r 0 i = decide (i=0)) ∧
      (∀ t i, row r (t+1) i = if i = -(r:Int)-2 then row r t (i-1)
         else xor (row r t (i-1)) (row r t (i+1))) ∧
      (∀ t, t < limitAt r → row r t 0 = pulse t 0) ∧
      row r (limitAt r) 0 ≠ pulse (limitAt r) 0 ∧
      ¬ EventuallyPeriodic (fun t => row r t 0)) ∧
    (∀ T p r, 0 < T → 0 < p → T+p ≤ limitAt r →
      ¬ Seen (fun t => row r t 0) T p (limitAt r) ∧
        Seen (fun t => row r t 0) T p (limitAt r+1)) := by
  refine ⟨⟨1,1,by decide,?_⟩,fun r => ⟨singleton r,evolves r,(cutoff r).1,(cutoff r).2,
    aperiodic r⟩,breaks_exactly⟩
  intro t ht
  exact (blank (t+1) (by omega)).trans (blank t (by omega)).symm

end Control
end
