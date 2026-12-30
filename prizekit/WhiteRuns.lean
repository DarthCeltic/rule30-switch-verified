import Ruliology.CellularAutomata.Rule30Prize

/-! # Reading white runs from the preceding black tick -/

/-! ## Beat -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
namespace Beat
set_option autoImplicit false

def Run (t : Nat) (b : Bool) (n : Nat) : Prop :=
  (∀ i, i < n → cell (t+i) 0 = b) ∧ cell (t+n) 0 ≠ b

def Hollow (t n : Nat) : Prop :=
  ∀ x : Int, -(n:Int) ≤ x → x ≤ (n:Int) → cell t x = false

/-- Depth n+1 endpoints arrive at the two neighbors after exactly n steps. -/
theorem approach (t n : Nat) (h : Hollow t n) :
    (∀ i, i ≤ n → cell (t+i) 0 = false) ∧
    cell (t+n) (-1) = cell t (-(n:Int)-1) ∧
    cell (t+n) 1 = cell t ((n:Int)+1) := by
  induction n generalizing t with
  | zero =>
    refine ⟨?_, rfl, rfl⟩
    intro i hi
    rw [show i = 0 by omega, Nat.add_zero]
    exact h 0 (by omega) (by omega)
  | succ n ih =>
    have h' : Hollow (t+1) n := by
      intro x hx hy
      rw [cell, h (x-1) (by omega) (by omega), h x (by omega) (by omega),
          h (x+1) (by omega) (by omega)]
      rfl
    obtain ⟨a,b,c⟩ := ih (t+1) h'
    have move : t+n.succ = t+1+n := by omega
    rw [move]
    refine ⟨?_,b.trans ?_,c.trans ?_⟩
    · intro i hi
      cases i with
      | zero => exact h 0 (by omega) (by omega)
      | succ i =>
        rw [show t+i.succ=t+1+i by omega]
        exact a i (by omega)
    · rw [cell, h (-(n:Int)-1) (by omega) (by omega),
          h (-(n:Int)-1+1) (by omega) (by omega),
          show -(n:Int)-1-1 = -(n.succ:Int)-1 by omega]
      exact (show ∀ z : Bool, rule z false false = z by decide) _
    · rw [cell, h ((n:Int)+1-1) (by omega) (by omega),
          h ((n:Int)+1) (by omega) (by omega),
          show (n:Int)+1+1 = (n.succ:Int)+1 by omega]
      exact (show ∀ z : Bool, rule false false z = z by decide) _

/-- If just one endpoint is black the white run has length n+1. -/
theorem race (t n : Nat) (h : Hollow t n)
    (unequal : cell t (-(n:Int)-1) ≠ cell t ((n:Int)+1)) :
    Run t false (n+1) := by
  obtain ⟨a,b,c⟩ := approach t n h
  refine ⟨fun i hi => a i (by omega),?_⟩
  rw [← Nat.add_assoc, cell, show (0:Int)-1 = -1 by rfl, show (0:Int)+1 = 1 by rfl,
    a n (by omega),b,c]
  exact (show ∀ x y : Bool, x ≠ y → rule x false y ≠ false by decide) _ _ unequal

def alt (b : Bool) : Nat → Bool
  | 0 => b
  | i+1 => !(alt b i)

def Break (t : Nat) (b : Bool) (n : Nat) : Prop :=
  (∀ i, i < n → cell t (-(i:Int)) = alt b i) ∧ cell t (-(n:Int)) ≠ alt b n

/-- A deviation from the alternating reference moves one depth per step. -/
theorem travel (t : Nat) (b : Bool) (n : Nat)
    (pat : Break t b n) (openGate : b = false → cell t 1 = true) : Run t b n := by
  induction n generalizing t with
  | zero =>
    refine ⟨fun i h => by omega,?_⟩
    simpa [alt] using pat.2
  | succ n ih =>
    have at0 : cell t 0 = b := by simpa [alt] using pat.1 0 (by omega)
    have update (i : Nat) (hi : i ≤ n) :
        cell (t+1) (-(i:Int)) = !(cell t (-(i.succ:Int))) := by
      have gate : (cell t (-(i:Int)) || cell t (-(i:Int)+1)) = true := by
        cases i with
        | zero =>
          change (cell t 0 || cell t 1) = true
          rw [at0]
          cases hb : b with
          | false => rw [openGate hb]; rfl
          | true => rfl
        | succ i =>
          rw [show -(i.succ:Int)+1 = -(i:Int) by omega,
            pat.1 i.succ (by omega), pat.1 i (by omega),alt]
          exact (show ∀ z : Bool, (!z || z) = true by decide) _
      rw [cell,rule,gate,show -(i:Int)-1 = -(i.succ:Int) by omega]
      exact (show ∀ z : Bool, xor z true = !z by decide) _
    have pat' : Break (t+1) b n := by
      constructor
      · intro i hi
        rw [update i (by omega),pat.1 i.succ (by omega),alt,Bool.not_not]
      · rw [update n (by omega)]
        have hbad := pat.2
        rw [alt] at hbad
        exact (show ∀ x y : Bool, x ≠ (!y) → (!x) ≠ y by decide) _ _ hbad
    have gate' : b = false → cell (t+1) 1 = true := by
      intro hb
      rw [cell, show (1:Int)-1=0 by rfl,at0,hb,openGate hb]
      rfl
    obtain ⟨a,z⟩ := ih (t+1) pat' gate'
    refine ⟨?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact at0
      | succ i =>
        rw [show t+i.succ=t+1+i by omega]
        exact a i (by omega)
    · rw [show t+n.succ=t+1+n by omega]
      exact z

theorem black (t n : Nat) (pat : Break t true n) : Run t true n :=
  travel t true n pat (by intro bad; contradiction)

/-- k=n+1. The tie is read at t+k−1, before the simultaneous arrival. -/
theorem tied (t n d : Nat) (h : Hollow t n)
    (west : cell t (-(n:Int)-1) = true) (east : cell t ((n:Int)+1) = true)
    (pat : Break (t+n) false d) :
    2 ≤ d ∧ Run t false (n+d) := by
  obtain ⟨a,b,c⟩ := approach t n h
  have l := b.trans west
  have r := c.trans east
  obtain ⟨stay,stop⟩ := travel (t+n) false d pat (fun _ => r)
  refine ⟨?_,?_,?_⟩
  · by_cases hd : d = 0
    · subst d; exact False.elim (stop (a n (by omega)))
    by_cases ho : d = 1
    · subst d
      exfalso
      apply stop
      rw [cell, show (0:Int)-1 = -1 by rfl, show (0:Int)+1 = 1 by rfl,l,r,a n (by omega)]
      rfl
    omega
  · intro i hi
    by_cases le : i ≤ n
    · exact a i le
    have z := stay (i-n) (by omega)
    rwa [show t+n+(i-n)=t+i by omega] at z
  · rw [← Nat.add_assoc]
    exact stop

/-- Starting with 101, the first black at −2 releases the center two ticks
    later. The equivalence preserves the first-hit requirement on both sides. -/
theorem release (t d : Nat) (w : cell t (-1) = true)
    (m : cell t 0 = false) (e : cell t 1 = true) :
    Run t false (d+2) ↔
      (∀ i, i < d → cell (t+i) (-2) = false) ∧ cell (t+d) (-2) = true := by
  have dynamics (t : Nat) (w : cell t (-1) = true) (m : cell t 0 = false)
      (e : cell t 1 = true) :
      cell (t+1) 0 = false ∧ cell (t+1) 1 = true ∧
      cell (t+1) (-1) = !(cell t (-2)) ∧ cell (t+2) 0 = cell t (-2) := by
    have m' : cell (t+1) 0 = false := by
      change rule (cell t (-1)) (cell t 0) (cell t 1) = false
      rw [w,m,e]
      rfl
    have e' : cell (t+1) 1 = true := by
      change rule (cell t 0) (cell t 1) (cell t 2) = true
      rw [m,e]
      rfl
    have w' : cell (t+1) (-1) = !(cell t (-2)) := by
      change rule (cell t (-2)) (cell t (-1)) (cell t 0) = _
      rw [w,m]
      exact (show ∀ z : Bool, rule z true false = !z by decide) _
    have m'' : cell (t+2) 0 = cell t (-2) := by
      change rule (cell (t+1) (-1)) (cell (t+1) 0) (cell (t+1) 1) = _
      rw [w',m',e']
      exact (show ∀ z : Bool, rule (!z) false true = z by decide) _
    exact ⟨m', e', w', m''⟩
  induction d generalizing t with
  | succ n ih =>
      obtain ⟨m',e',w',m''⟩ := dynamics t w m e
      constructor
      · rintro ⟨stay,stop⟩
        have h := stay 2 (by omega)
        rw [m''] at h
        rw [h] at w'
        have sub : Run (t+1) false (n+2) := by
          constructor
          · intro i hi
            rw [show t+1+i = t+(i+1) by omega]
            exact stay _ (by omega)
          · rw [show t+1+(n+2) = t+(n.succ+2) by omega]
            exact stop
        obtain ⟨a,b⟩ := (ih (t+1) w' m' e').mp sub
        constructor
        · intro i hi
          cases i with
          | zero => exact h
          | succ i =>
            rw [show t+i.succ = t+1+i by omega]
            exact a i (by omega)
        · rw [show t+n.succ = t+1+n by omega]
          exact b
      · rintro ⟨a,b⟩
        have h : cell t (-2) = false := a 0 (by omega)
        rw [h] at w'
        have sub : Run (t+1) false (n+2) := by
          apply (ih (t+1) w' m' e').mpr
          constructor
          · intro i hi
            rw [show t+1+i = t+(i+1) by omega]
            exact a _ (by omega)
          · rw [show t+1+n = t+n.succ by omega]
            exact b
        constructor
        · intro i hi
          cases i with
          | zero => exact m
          | succ i =>
            rw [show t+i.succ = t+1+i by omega]
            exact sub.1 i (by omega)
        · rw [show t+(n.succ+2) = t+1+(n+2) by omega]
          exact sub.2
  | zero =>
      obtain ⟨m',e',w',m''⟩ := dynamics t w m e
      constructor
      · rintro ⟨_,stop⟩
        change cell (t+2) 0 ≠ false at stop
        rw [m''] at stop
        exact ⟨fun i hi => by omega, (show ∀ z : Bool, z ≠ false → z = true by decide) _ stop⟩
      · rintro ⟨_,hit⟩
        constructor
        · intro i hi
          rcases (show i = 0 ∨ i = 1 by omega) with h|h
          · subst i; exact m
          · subst i; exact m'
        · change cell (t+2) 0 ≠ false
          rw [m'',show cell t (-2) = true from hit]
          decide

/-- At the last black, comparing W₂ with the eastern gate decides whether
    the new white lasts only one tick. Both next neighbors are also known. -/
theorem down (t : Nat) (c : cell t 0 = true) (w : cell t (-1) = true) :
    cell (t+1) 0 = false ∧ cell (t+1) (-1) = !(cell t (-2)) ∧
    cell (t+1) 1 = !(cell t 1 || cell t 2) ∧
    cell (t+2) 0 = (cell t (-2) ^^ (cell t 1 || cell t 2)) := by
  change rule (cell t (-1)) (cell t 0) (cell t 1) = false ∧
    rule (cell t (-2)) (cell t (-1)) (cell t 0) = _ ∧
    rule (cell t 0) (cell t 1) (cell t 2) = _ ∧
    rule (rule (cell t (-2)) (cell t (-1)) (cell t 0)) (rule (cell t (-1)) (cell t 0) (cell t 1))
      (rule (cell t 0) (cell t 1) (cell t 2)) = _
  rw [c,w]
  exact (show ∀ u v z : Bool, rule true true v = false ∧
    rule u true true = !u ∧ rule true v z = !(v || z) ∧
    rule (rule u true true) (rule true true v) (rule true v z) = (u ^^ (v || z)) by decide) _ _ _

/-- At the last white, the next black lasts a single tick iff W₂ differs from W₁. -/
theorem up (t : Nat) (c : cell t 0 = false) (diff : cell t (-1) ≠ cell t 1) :
    cell (t+1) 0 = true ∧ cell (t+2) 0 = !(cell t (-2) ^^ cell t (-1)) := by
  change rule (cell t (-1)) (cell t 0) (cell t 1) = true ∧
    rule (rule (cell t (-2)) (cell t (-1)) (cell t 0)) (rule (cell t (-1)) (cell t 0) (cell t 1))
      (cell (t+1) 1) = _
  rw [c]
  exact (show ∀ u v z q : Bool, v ≠ z → rule v false z = true ∧
    rule (rule u v false) (rule v false z) q = !(u ^^ v) by decide) _ _ _ _ diff

/-- At a tied release W₂ = 1, W₃ gives the next black's second bit. -/
theorem afterTie (t : Nat) (w : cell t (-1) = true) (c : cell t 0 = false)
    (e : cell t 1 = true) (hit : cell t (-2) = true) :
    cell (t+1) 0 = false ∧ cell (t+2) 0 = true ∧ cell (t+3) 0 = cell t (-3) := by
  have h : cell (t+1) 0 = false := by
    change rule (cell t (-1)) (cell t 0) (cell t 1) = _
    rw [w,c,e]
    rfl
  have l : cell (t+1) (-1) = false := by
    change rule (cell t (-2)) (cell t (-1)) (cell t 0) = _
    rw [hit,w,c]
    rfl
  have r : cell (t+1) 1 = true := by
    change rule (cell t 0) (cell t 1) (cell t 2) = _
    rw [c,e]
    rfl
  obtain ⟨b,d⟩ := up (t+1) h (by rw [l,r]; decide)
  refine ⟨h,b,?_⟩
  have z : cell (t+1) (-2) = rule (cell t (-3)) (cell t (-2)) (cell t (-1)) := rfl
  rw [l, z, hit, w] at d
  exact d.trans ((show ∀ x : Bool, (!(rule x true true ^^ false)) = x by decide) _)

end Beat
end

/-! ## RunClass -/
section
open Ruliology.CellularAutomata Rule30Jen
namespace RunClass
set_option autoImplicit false

/-- Runs of black on the last black row t. Both start next to the center.
    b is the next eastern cell after the first white. -/
def West (t j : Nat) : Prop :=
  0 < j ∧ (∀ i : Nat, i ≤ j → cell t (-(i:Int)) = true) ∧
    cell t (-(j:Int)-1) = false

def East (t k : Nat) (b : Bool) : Prop :=
  (∀ i : Nat, i ≤ k → cell t (i:Int) = true) ∧
    cell t ((k:Int)+1) = false ∧ cell t ((k:Int)+2) = b

def waitE (k : Nat) (b : Bool) : Nat := k + if b then 1 else 0

/-- At the first white row a second black approaches from each side.
    The western distance is j. The eastern distance is q+1. -/
def Front (s j q : Nat) : Prop :=
  0 < j ∧
  (∀ i : Nat, i < j → cell s (-(i:Int)) = false) ∧
  cell s (-(j:Int)) = true ∧
  (∀ i : Nat, i ≤ q → cell s (i:Int) = false) ∧
  cell s ((q:Int)+1) = true

theorem launch {t j k : Nat} {b : Bool} (hw : West t j) (he : East t k b) :
    Front (t+1) j (waitE k b) := by
  obtain ⟨hj,w,stop⟩ := hw
  obtain ⟨e,gap,extra⟩ := he
  have wb (i : Nat) (hi : i < j) : cell (t+1) (-(i:Int)) = false := by
    rw [cell, show -(i:Int)-1 = -((i+1:Nat):Int) by omega, w (i+1) hi, w i (by omega)]
    rfl
  have hit : cell (t+1) (-(j:Int)) = true := by
    rw [cell,stop,w j (by omega)]
    rfl
  have eb (i : Nat) (hi : i ≤ k) : cell (t+1) (i:Int) = false := by
    by_cases h : i = 0
    · subst i
      exact wb 0 hj
    rw [cell,show (i:Int)-1 = ((i-1:Nat):Int) by omega, e (i-1) (by omega), e i hi]
    rfl
  have gate : cell (t+1) ((k:Int)+1) = !b := by
    rw [cell, show (k:Int)+1-1 = (k:Int) by omega,
        show (k:Int)+1+1 = (k:Int)+2 by omega, e k (by omega),gap,extra]
    cases b <;> rfl
  refine ⟨hj,wb,hit,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ k
    · exact eb _ h
    unfold waitE at hi
    cases b with
    | false => simp at hi; omega
    | true =>
      simp at hi
      rw [show (i:Int) = (k:Int)+1 by omega]
      exact gate
  · cases b with
    | false => exact gate
    | true =>
      have idx : ((waitE k true):Int)+1 = (k:Int)+2 := by simp [waitE]; omega
      rw [idx,cell,show (k:Int)+2-1 = (k:Int)+1 by omega,gap,extra]
      rfl

theorem hollow {s j q n : Nat} (f : Front s j q) (w : n < j) (e : n ≤ q) :
    Beat.Hollow s n := by
  intro x lo hi
  by_cases h : x < 0
  · rw [show x = -(x.natAbs:Int) by omega]
    apply f.2.1
    omega
  · rw [show x = (x.natAbs:Int) by omega]
    apply f.2.2.2.1
    omega

theorem odd_alt (m : Nat) : Beat.alt false (2*m+1) = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+1+1 by omega, Beat.alt, Beat.alt, ih]
    rfl

/-- The actual white exterior guarantees a finite departure from the alternating template. -/
theorem finite_break (s : Nat) : ∃ d, Beat.Break s false d := by
  have search (n : Nat) :
      (∀ i, i ≤ n → cell s (-(i:Int)) = Beat.alt false i) ∨
      ∃ d, Beat.Break s false d := by
    induction n with
    | zero =>
      by_cases h : cell s 0 = Beat.alt false 0
      · left; intro i hi; rw [show i = 0 by omega]; exact h
      · exact Or.inr ⟨0,fun i hi => by omega,h⟩
    | succ n ih =>
      rcases ih with ih | done
      · by_cases h : cell s (-((n+1:Nat):Int)) = Beat.alt false (n+1)
        · left; intro i hi
          by_cases z : i = n+1
          · subst i; exact h
          exact ih i (by omega)
        exact Or.inr ⟨n+1,fun i hi => ih i (by omega),h⟩
      exact Or.inr done
  rcases search (2*s+1) with all | done
  · have h := all (2*s+1) (by omega)
    rw [odd_alt, cell_eq_false_of_lt s _ (by omega)] at h
    contradiction
  exact done

theorem survives {s j q : Nat} (f : Front s j q) :
    ∃ m, Beat.Run s false (m+1) := by
  obtain ⟨hj,w,wh,e,eh⟩ := f
  have front : Front s j q := ⟨hj,w,wh,e,eh⟩
  by_cases a : j ≤ q
  · refine ⟨j-1,Beat.race s _ (hollow front (by omega) (by omega)) ?_⟩
    rw [show -((j-1:Nat):Int)-1 = -(j:Int) by omega,
        show ((j-1:Nat):Int)+1 = (j:Int) by omega, wh, e j a]
    decide
  by_cases h : q+1 < j
  · refine ⟨q,Beat.race s _ (hollow front (by omega) (by omega)) ?_⟩
    rw [show -(q:Int)-1 = -((q+1:Nat):Int) by omega,w (q+1) h,eh]
    decide
  obtain ⟨d,hd⟩ := finite_break (s+q)
  have b := Beat.tied s q d (hollow front (by omega) (by omega))
    (by rw [show -(q:Int)-1 = -(j:Int) by omega]; exact wh) eh hd
  have := b.1
  refine ⟨q+d-1,?_⟩
  rw [show q+d-1+1=q+d by omega]
  exact b.2

theorem sticks (t m : Nat) (wh : ∀ i, i < m → cell (t+i) 0 = false)
    (e : cell t 1 = true) : cell (t+m) 1 = true := by
  induction m with
  | zero => exact e
  | succ m ih =>
    change rule (cell (t+m) 0) (cell (t+m) 1) (cell (t+m) 2) = true
    rw [wh m (by omega), ih (fun i hi => wh i (by omega))]
    rfl

/-- The first row alone selects the finisher and the eastern marker on every white tick. -/
theorem readout {s j q m : Nat} (f : Front s j q) (r : Beat.Run s false (m+1)) :
    (cell (s+m) 1 = true ↔ q < j) ∧
    (∀ i, i ≤ m → (cell (s+i) 1 = true ↔ q ≤ i)) := by
  have hj := f.1
  obtain ⟨white,stop⟩ := r
  have before (i : Nat) (a : i < j) (b : i < q) : cell (s+i) 1 = false := by
    rw [(Beat.approach s i (hollow f a (by omega))).2.2,
        show (i:Int)+1 = ((i+1:Nat):Int) by omega]
    exact f.2.2.2.1 _ b
  by_cases early : j ≤ q
  · have bound : m < j := by
      apply Classical.byContradiction
      intro h
      have n := white (j-1+1) (by omega)
      have tr := Beat.approach s (j-1) (hollow f (by omega) (by omega))
      have w := tr.2.1
      rw [show -((j-1:Nat):Int)-1 = -(j:Int) by omega,f.2.2.1] at w
      have c := white (j-1) (by omega)
      rw [← Nat.add_assoc] at n
      change rule (cell (s+(j-1)) (-1)) (cell (s+(j-1)) 0) (cell (s+(j-1)) 1) = false at n
      rw [w,c,before (j-1) (by omega) (by omega)] at n
      contradiction
    constructor
    · rw [before m bound (by omega)]; simp [show ¬ q < j by omega]
    · intro i hi
      rw [before i (by omega) (by omega)]
      simp [show ¬ q ≤ i by omega]
  · have hq : q < j := by omega
    have low : q ≤ m := by
      apply Classical.byContradiction
      intro h
      exact stop ((Beat.approach s q (hollow f hq (by omega))).1 (m+1) (by omega))
    have first := (Beat.approach s q (hollow f hq (by omega))).2.2.trans f.2.2.2.2
    have on (i : Nat) (l : q ≤ i) (u : i ≤ m) : cell (s+i) 1 = true := by
      rw [show s+i = (s+q)+(i-q) by omega]
      apply sticks _ _ _ first
      intro k hk
      rw [Nat.add_assoc]
      exact white _ (by omega)
    refine ⟨iff_of_true (on m low (by omega)) hq, ?_⟩
    intro i hi
    by_cases h : q ≤ i
    · exact iff_of_true (on i h hi) h
    · rw [before i (by omega) (by omega)]
      simp [h]

theorem finisher {t j k : Nat} {b : Bool} (hw : West t j) (he : East t k b) :
    ∃ m, Beat.Run (t+1) false (m+1) ∧
      (cell (t+1+m) 1 = true ↔ waitE k b < j) ∧
      (∀ i, i ≤ m → (cell (t+1+i) 1 = true ↔ waitE k b ≤ i)) := by
  have f := launch hw he
  obtain ⟨m,r⟩ := survives f
  exact ⟨m,r,readout f r⟩

/-- Same-time east input of the three-tick comparison. The two center
    bits a,b and a subsequent white are assumed, not predicted. -/
def eastTerm (a b x y z : Bool) : Bool :=
  if a then
    if b then !(x && (y || z)) else !(xor (x || y) (x && (y || z)))
  else xor b (x || y || z)

private theorem short_check :
    ∀ l w v a x y z : Bool, ∀ b : Bool, b = rule v a x →
      rule (rule w v a) b (rule a x y) = false →
      rule (rule (rule l w v) (rule w v a) b) false
        (rule b (rule a x y) (rule x y z)) =
        xor l (eastTerm a b x y z) := by decide

theorem three_ticks (s : Nat) (h : cell (s+2) 0 = false) :
    cell (s+3) 0 = xor (cell s (-3))
      (eastTerm (cell s 0) (cell (s+1) 0) (cell s 1) (cell s 2) (cell s 3)) := by
  change rule (cell (s+2) (-1)) (cell (s+2) 0) (cell (s+2) 1) = _
  rw [h]
  exact short_check (cell s (-3)) (cell s (-2)) (cell s (-1)) (cell s 0)
    (cell s 1) (cell s 2) (cell s 3) (cell (s+1) 0) rfl h

private theorem same_length {s n r : Nat} (h : Beat.Run s false n)
    (k : Beat.Run s false r) : n = r := by
  by_cases a : n < r
  · exact False.elim (h.2 (k.1 n a))
  by_cases b : r < n
  · exact False.elim (k.2 (h.1 r b))
  omega

theorem lengths {s j q r : Nat} (f : Front s j q) (run : Beat.Run s false r) :
    (j ≤ q ∧ r = j) ∨ (q+1 < j ∧ r = q+1) ∨ (j = q+1 ∧ j < r) := by
  have hj := f.1
  by_cases a : j ≤ q
  · have win : Beat.Run s false (j-1+1) := by
      apply Beat.race s (j-1) (hollow f (by omega) (by omega))
      rw [show -((j-1:Nat):Int)-1 = -(j:Int) by omega,
          show ((j-1:Nat):Int)+1 = (j:Int) by omega, f.2.2.1, f.2.2.2.1 j a]
      decide
    have := same_length run win
    exact Or.inl ⟨a,by omega⟩
  by_cases b : q+1 < j
  · have win : Beat.Run s false (q+1) := by
      apply Beat.race s q (hollow f (by omega) (by omega))
      rw [show -(q:Int)-1 = -((q+1:Nat):Int) by omega,f.2.1 (q+1) b,f.2.2.2.2]
      decide
    exact Or.inr (Or.inl ⟨b,same_length run win⟩)
  obtain ⟨d,hd⟩ := finite_break (s+q)
  have z := Beat.tied s q d (hollow f (by omega) (by omega))
    (by rw [show -(q:Int)-1 = -(j:Int) by omega]; exact f.2.2.1) f.2.2.2.2 hd
  have := same_length run z.2
  have hd' := z.1
  exact Or.inr (Or.inr ⟨by omega,by omega⟩)

/-- East delay clipped to the number of white ticks, read from the clipped west length. -/
def marker (r j : Nat) : Nat :=
  if j = r then r else if j = r+1 then r-1 else j-1

theorem clipped {s j q r : Nat} (f : Front s j q) (run : Beat.Run s false r) :
    min q r = marker r (min j (r+1)) := by
  have h := lengths f run
  unfold marker
  split
  · omega
  · split <;> omega

theorem inverse {s j q r : Nat} (f : Front s j q) (run : Beat.Run s false r) :
    min j (r+1) = if min q r = r then r else
      if min q r = r-1 then r+1 else min q r+1 := by
  have h := lengths f run
  split
  · omega
  · split <;> omega

/-- All east readings agree between equal-length white runs iff the clipped
    western black lengths on the two preceding rows are equal. -/
theorem return_iff {s t j k q u m : Nat} (a : Front s j q) (b : Front t k u)
    (ra : Beat.Run s false (m+1)) (rb : Beat.Run t false (m+1)) :
    (∀ i, i ≤ m → cell (s+i) 1 = cell (t+i) 1) ↔
      min j (m+2) = min k (m+2) := by
  have ea := (readout a ra).2
  have eb := (readout b rb).2
  constructor
  · intro h
    have same : min q (m+1) = min u (m+1) := by
      have link (i : Nat) (hi : i ≤ m) : q ≤ i ↔ u ≤ i := by
        rw [← ea i hi, ← eb i hi, h i hi]
      by_cases l : q ≤ m
      · have w := (link q l).mp (by omega)
        have o := (link u (by omega)).mpr (by omega)
        omega
      by_cases l' : u ≤ m
      · have o := (link u l').mpr (by omega)
        omega
      omega
    have ha := inverse a ra
    have hb := inverse b rb
    rw [same] at ha
    exact ha.trans hb.symm
  · intro h i hi
    have eq := clipped a ra
    rw [h, ← clipped b rb] at eq
    have equiv := (ea i hi).trans ((show q ≤ i ↔ u ≤ i by omega).trans (eb i hi).symm)
    cases x : cell (s+i) 1 <;> cases y : cell (t+i) 1 <;> simp [x,y] at equiv ⊢

private theorem right_out (t : Nat) (x : Int) (h : (t:Int) < x) : cell t x = false := by
  induction t generalizing x with
  | zero =>
    rw [cell]
    simp [show x ≠ 0 by omega]
  | succ t ih =>
    rw [cell, ih (x-1) (by omega), ih x (by omega), ih (x+1) (by omega)]
    rfl

private theorem boundary (a : Nat → Bool) (h : a 0 = true) (n : Nat) (z : a n = false) :
    ∃ j, (∀ i, i ≤ j → a i = true) ∧ a (j+1) = false := by
  have find (r : Nat) : (∀ i, i ≤ r → a i = true) ∨
      ∃ j, (∀ i, i ≤ j → a i = true) ∧ a (j+1) = false := by
    induction r with
    | zero =>
      left
      intro i hi
      rw [show i=0 by omega,h]
    | succ r ih =>
      rcases ih with pre | done
      · cases v : a (r+1) with
        | false => exact Or.inr ⟨r,pre,v⟩
        | true =>
          left
          intro i hi
          by_cases e : i=r+1
          · rw [e,v]
          exact pre i (by omega)
      exact Or.inr done
  rcases find n with all | done
  · have := all n (by omega)
    rw [z] at this
    contradiction
  exact done

/-- Every black-to-white transition on the genuine orbit has these finite lengths,
    and the comparison predicts the finisher without assuming the next duration. -/
theorem every_drop (t : Nat) (h : cell t 0 = true) (z : cell (t+1) 0 = false) :
    ∃ j k b m, West t j ∧ East t k b ∧ Beat.Run (t+1) false (m+1) ∧
      (cell (t+1+m) 1 = true ↔ waitE k b < j) ∧
      (∀ i, i ≤ m → (cell (t+1+i) 1 = true ↔ waitE k b ≤ i)) := by
  obtain ⟨j,left,gap⟩ := boundary (fun i => cell t (-(i:Int))) h (t+1)
    (cell_eq_false_of_lt _ _ (by omega))
  obtain ⟨k,right,endE⟩ := boundary (fun i => cell t (i:Int)) h (t+1)
    (right_out _ _ (by omega))
  have l : cell t (-1) = true := by
    change rule (cell t (-1)) (cell t 0) (cell t 1) = false at z
    rw [h] at z
    cases v : cell t (-1) with
    | false => rw [v] at z; contradiction
    | true => rfl
  have w : West t j := by
    refine ⟨?_,left,?_⟩
    · by_cases u : j=0
      · subst j
        change cell t (-1) = false at gap
        rw [l] at gap
        contradiction
      omega
    · rw [show -(j:Int)-1 = -((j+1:Nat):Int) by omega]
      exact gap
  have e : East t k (cell t ((k:Int)+2)) := by
    refine ⟨right,?_,rfl⟩
    rw [show (k:Int)+1=((k+1:Nat):Int) by omega]
    exact endE
  obtain ⟨m,result⟩ := finisher w e
  exact ⟨j,k,_,m,w,e,result⟩

end RunClass
end

/-! ## Cover -/
section
open Ruliology.CellularAutomata Rule30Jen
namespace Cover
set_option autoImplicit false

/-- Two adjacent copies containing t anywhere. The lag is not necessarily minimal. -/
def SquareAt (f : Nat → Bool) (t a p : Nat) : Prop :=
  0 < p ∧ a ≤ t ∧ t < a+2*p ∧ ∀ i, i < p → f (a+i) = f (a+p+i)

private theorem least (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ k, P k ∧ ∀ i, i < k → ¬P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases done : ∀ i, i < n → ¬P i
    · exact ⟨n,h,done⟩
    · apply Classical.byContradiction
      intro no
      apply done
      intro i hi hp
      exact no (ih i hi hp)

private theorem other (a b c : Bool) (h : a ≠ c) (g : b ≠ c) : a=b := by
  revert h g; cases a <;> cases b <;> cases c <;> decide

/-- A repeated letter lies inside a square. Either it ends the first copy
    or it begins the second. No transition law is used. -/
theorem binary (f : Nat → Bool) (s t : Nat) (lt : s < t) (eq : f s = f t) :
    ∃ a p, SquareAt f t a p ∧ p ≤ t-s := by
  let P := fun d => 0 < d ∧ d ≤ t-s ∧ (f (t-d) = f t ∨ f (t+d) = f t)
  have start : P (t-s) := by
    exact ⟨by omega,by omega,Or.inl (by rwa [show t-(t-s)=s by omega])⟩
  obtain ⟨d,⟨pos,size,side⟩,low⟩ := least P _ start
  have L (i : Nat) (h : t-d < i) (k : i < t) : f i ≠ f t := by
    intro q
    exact low (t-i) (by omega) ⟨by omega,by omega,Or.inl (by rwa [show t-(t-i)=i by omega])⟩
  have R (i : Nat) (h : t < i) (k : i < t+d) : f i ≠ f t := by
    intro q
    exact low (i-t) (by omega) ⟨by omega,by omega,Or.inr (by rwa [show t+(i-t)=i by omega])⟩
  rcases side with left | right
  · refine ⟨t-d,d,⟨pos,by omega,by omega,?_⟩,size⟩
    intro i hi
    by_cases e : i=0
    · rw [e,Nat.add_zero,Nat.add_zero,show t-d+d=t by omega]
      exact left
    exact other _ _ (f t) (L _ (by omega) (by omega)) (R _ (by omega) (by omega))
  · refine ⟨t+1-d,d,⟨pos,by omega,by omega,?_⟩,size⟩
    intro i hi
    by_cases e : i+1=d
    · rw [show t+1-d+i=t by omega,show t+1-d+d+i=t+d by omega]
      exact right.symm
    exact other _ _ (f t) (L _ (by omega) (by omega)) (R _ (by omega) (by omega))

theorem dot (t : Nat) (skip : t ≠ 2) : ∃ a p, SquareAt (fun n => cell n 0) t a p := by
  have early : cell 0 0 = cell 1 0 := by decide
  by_cases little : t ≤ 1
  · refine ⟨0,1,by decide,by omega,by omega,?_⟩
    intro i hi
    rw [show i=0 by omega]
    exact early
  have seen : ∃ s, s<t ∧ cell s 0 = cell t 0 := by
    cases q : cell t 0
    · exact ⟨2,by omega,by decide⟩
    · exact ⟨0,by omega,by decide⟩
  obtain ⟨s,lt,eq⟩ := seen
  obtain ⟨a,p,w,_⟩ := binary (fun n => cell n 0) s t lt eq
  exact ⟨a,p,w⟩

end Cover
end
