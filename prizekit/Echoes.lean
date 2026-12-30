import Ruliology.CellularAutomata.Rule30Prize
import Std

/-! # Western sources and conditional constraints under periodicity -/

/-! ## Edge -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize

namespace Edge
set_option autoImplicit false

def row (t i : Nat) : Bool := cell t (-(i : Int))

/-- The linear west is driven by the actual center from the same white west. -/
def lin : Nat → Nat → Bool
  | t, 0 => center t
  | 0, _+1 => false
  | t+1, i+1 => xor (lin t (i+2)) (lin t i)

theorem row_step (t i : Nat) :
    row (t+1) (i+1) = rule (row t (i+2)) (row t (i+1)) (row t i) := by
  unfold row
  rw [cell, show -((i+1 : Nat) : Int) - 1 = -((i+2 : Nat) : Int) by omega,
    show -((i+1 : Nat) : Int) + 1 = -(i : Int) by omega]

theorem lin_step (t i : Nat) :
    lin (t+1) (i+1) = xor (lin t (i+2)) (lin t i) := by
  rw [lin]

theorem row_out (t i : Nat) (hi : t < i) : row t i = false :=
  cell_eq_false_of_lt t (-(i : Int)) (by omega)

theorem lin_out (t i : Nat) (hi : t < i) : lin t i = false := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i => rfl
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [lin_step, ih (i+2) (by omega), ih i (by omega)]
      rfl

private abbrev Five := Bool × Bool × Bool × Bool × Bool

private def tip (x : Nat → Nat → Bool) (n : Nat) : Five :=
  (x (n+4) (n+4), x (n+4) (n+3), x (n+4) (n+2), x (n+4) (n+1), x (n+4) n)

private def move (g : Bool → Bool → Bool → Bool) (v : Five) : Five :=
  (g false false v.1, g false v.1 v.2.1, g v.1 v.2.1 v.2.2.1,
   g v.2.1 v.2.2.1 v.2.2.2.1, g v.2.2.1 v.2.2.2.1 v.2.2.2.2)

private theorem advance (x : Nat → Nat → Bool) (g : Bool → Bool → Bool → Bool)
    (step : ∀ t i, x (t+1) (i+1) = g (x t (i+2)) (x t (i+1)) (x t i))
    (blank : ∀ t i, t < i → x t i = false) (n : Nat) :
    tip x (n+1) = move g (tip x n) := by
  change (x (n+4+1) (n+4+1), x (n+4+1) (n+3+1), x (n+4+1) (n+2+1),
    x (n+4+1) (n+1+1), x (n+4+1) (n+1)) = _
  rw [step (n+4) (n+4), step (n+4) (n+3), step (n+4) (n+2),
    step (n+4) (n+1), step (n+4) n, blank (n+4) (n+4+2) (by omega),
    blank (n+4) (n+4+1) (by omega)]
  rfl

private theorem cycle (q : Nat) :
    tip row (4*q) = (true,true,false,false,true) ∧
    tip lin (4*q) = (true,true,false,false,true) := by
  have R := advance row rule row_step row_out
  have L := advance lin (fun a _ b => xor a b) lin_step lin_out
  induction q with
  | zero => exact ⟨rfl, rfl⟩
  | succ q ih =>
    rw [show 4 * (q+1) = 4*q+1+1+1+1 by omega]
    rw [R, R, R, R, ih.1, L, L, L, L, ih.2]
    exact ⟨rfl, rfl⟩

/-- At each positive multiple of four the five outermost cells coincide. -/
theorem edge (q i : Nat) (hq : 0 < q) (hi : 4*q < i+5) :
    row (4*q) i = lin (4*q) i := by
  by_cases out : 4*q < i
  · rw [row_out _ _ out, lin_out _ _ out]
  cases q with
  | zero => omega
  | succ q =>
    have e : tip row (4*q) = tip lin (4*q) := (cycle q).1.trans (cycle q).2.symm
    rw [show 4*(q+1) = 4*q+4 by omega]
    have pos : i = 4*q+4 ∨ i = 4*q+3 ∨ i = 4*q+2 ∨ i = 4*q+1 ∨ i = 4*q := by omega
    rcases pos with rfl | rfl | rfl | rfl | rfl
    · exact congrArg (fun v : Five => v.1) e
    · exact congrArg (fun v : Five => v.2.1) e
    · exact congrArg (fun v : Five => v.2.2.1) e
    · exact congrArg (fun v : Five => v.2.2.2.1) e
    · exact congrArg (fun v : Five => v.2.2.2.2) e

end Edge
end

/-! ## Transport -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge
namespace Align
set_option autoImplicit false

def residual (t : Nat) : Bool := xor (row t 1) (lin t 1)
def source (t i : Nat) : Bool := row t (i+1) && !(row t i)

/-- Only source times cut, ..., cut+n-1 enter this zero-start response. -/
def late (cut : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | _+1, 0 => false
  | n+1, i+1 => xor (xor (late cut n (i+2)) (late cut n i)) (source (cut+n) i)

def gap (cut n i : Nat) : Bool :=
  xor (xor (row (cut+n) i) (lin (cut+n) i)) (late cut n i)

theorem at_zero (cut n : Nat) : gap cut n 0 = false := by
  have z : late cut n 0 = false := by cases n <;> rfl
  unfold gap
  rw [z, lin]
  have eq : row (cut+n) 0 = center (cut+n) := rfl
  rw [eq]
  cases center (cut+n) <;> rfl

theorem homogeneous (cut n i : Nat) :
    gap cut (n+1) (i+1) = xor (gap cut n (i+2)) (gap cut n i) := by
  have aux : ∀ a b c d e f g : Bool,
      xor (xor (rule a b c) (xor d e)) (xor (xor f g) (b && !c)) =
        xor (xor (xor a d) f) (xor (xor c e) g) := by decide
  unfold gap
  rw [← Nat.add_assoc, row_step, lin_step, late]
  apply aux

theorem support (q n i : Nat) (hq : 0 < q) (bound : 4*q+n < i+5) :
    gap (4*q) n i = false := by
  induction n generalizing i with
  | zero =>
    unfold gap
    rw [Nat.add_zero, edge q i hq (by omega)]
    cases lin (4*q) i <;> rfl
  | succ n ih =>
    cases i with
    | zero => exact at_zero _ _
    | succ i =>
      rw [homogeneous, ih (i+2) (by omega), ih i (by omega)]
      rfl

def sym (cut n : Nat) (i : Int) := gap cut n i.natAbs

theorem sym_step (a n : Nat) (i : Int) :
    sym a (n+1) i = xor (sym a n (i-1)) (sym a n (i+1)) := by
  unfold sym
  by_cases z : i = 0
  · subst i
    change gap a (n+1) 0 = xor (gap a n 1) (gap a n 1)
    rw [at_zero]
    cases gap a n 1 <;> rfl
  obtain ⟨j,hj⟩ : ∃ j, i.natAbs = j+1 := ⟨i.natAbs-1, by omega⟩
  rw [hj, homogeneous]
  by_cases h : i < 0
  · rw [show (i-1).natAbs = j+2 by omega, show (i+1).natAbs = j by omega]
  · rw [show (i-1).natAbs = j by omega, show (i+1).natAbs = j+2 by omega]
    cases gap a n j <;> cases gap a n (j+2) <;> rfl

theorem collapse : ∀ a b c : Bool, xor (xor a b) (xor b c) = xor a c := by decide

theorem reflect_jump (a n k : Nat) (i : Int) :
    sym a (n+2^k) i = xor (sym a n (i-((2^k : Nat) : Int)))
      (sym a n (i+((2^k : Nat) : Int))) := by
  induction k generalizing n i with
  | zero => exact sym_step a n i
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc, ih, ih, ih]
    rw [show i-((2^k:Nat):Int)+((2^k:Nat):Int) = i by omega,
        show i+((2^k:Nat):Int)-((2^k:Nat):Int) = i by omega, collapse]
    congr 2 <;> omega

/-- Every early contribution together vanishes on this entire band. -/
theorem late_only (q k t : Nat) (hq : 0 < q)
    (lo : 2^k+4*q ≤ t) (hi : t ≤ 2*2^k+3) :
    residual t = late (4*q) (t-4*q) 1 := by
  let n := t-4*q-2^k
  have he : n+2^k=t-4*q := by unfold n; omega
  have start : 4*q+(n+2^k) = t := by omega
  have a := reflect_jump (4*q) n k 1
  unfold sym at a
  rw [support q n _ hq (by omega), support q n _ hq (by omega)] at a
  change gap (4*q) (n+2^k) 1 = false at a
  unfold gap at a
  rw [start, he] at a
  exact (show ∀ x y : Bool, xor x y = false → x=y by decide) (residual t) _ a

/-- Exact propagation of any dyadic jump that does not cross the driven boundary. -/
theorem lin_jump (k t i : Nat) (h : 2^k ≤ i) :
    lin (t+2^k) i = xor (lin t (i+2^k)) (lin t (i-2^k)) := by
  induction k generalizing t i with
  | zero =>
    cases i with
    | zero => simp at h
    | succ i => exact lin_step t i
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_two] at h ⊢
    rw [← Nat.add_assoc, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    rw [show i+2^k-2^k=i by omega, show i-2^k+2^k=i by omega,collapse,
        show i-2^k-2^k=i-(2^k+2^k) by omega, Nat.add_assoc]

def echo (c : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, t => xor (echo c k t) (c (t+1-2^(k+1)))

theorem peel (k t : Nat) (lo : 2^k ≤ t+1) :
    lin t 1 = xor (echo center k t) (lin (t+1-2^k) (2^k)) := by
  induction k with
  | zero => simp [echo]
  | succ k ih =>
    have d : 2^(k+1) = (2^k:Nat) + 2^k := by rw [Nat.pow_succ,Nat.mul_two]
    rw [ih (by omega), echo, show t+1-2^k=t+1-2^(k+1)+2^k by omega,
        lin_jump k _ _ (Nat.le_refl _), Nat.sub_self, ← d,
        show lin (t+1-2^(k+1)) 0 = center (t+1-2^(k+1)) by rw [lin]]
    exact (show ∀ a b c : Bool, xor a (xor b c) = xor (xor a c) b by decide) _ _ _

theorem lin_echo (k t : Nat) (lo : 2^k ≤ t+1) (hi : t+1 < 2^(k+1)) :
    lin t 1 = echo center k t := by
  rw [Nat.pow_succ] at hi
  rw [peel k t lo, lin_out _ _ (by omega)]
  simp

end Align
end

/-! ## Balance -/
section
namespace Align
set_option autoImplicit false

abbrev Bits := Nat → Bool
def Valid (w x : Bits) : Prop :=
  (∀ t, w t = true → x t = true) ∧
  (∀ t, w t = false → w (t+1) = false → x t = true → x (t+1) = true)
def Per (p : Nat) (w : Bits) : Prop := ∀ t, w (t+p) = w t

private def rise (c d : Bool) : Nat := if !c && d then 1 else 0
private def mass (c i j : Bool) : Nat := if c || !(i || j) then 1 else 0

-- A rise of the disagreement consumes a quiet white state or a black date.
private theorem stepCost : ∀ c d i j x y : Bool,
    (c = true → i = true) → (c = true → j = true) →
    (d = true → x = true) → (d = true → y = true) →
    (c = false → d = false → i = true → x = true) →
    (c = false → d = false → j = true → y = true) →
    rise (xor i j) (xor x y) + mass d x y ≤ rise c d + mass c i j := by decide

private def spanR (r : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => spanR r a n + r (a+n)

-- Subtracting a sliding sum turns the translated rise counts into a
-- nonincreasing integer. Periodicity then makes every step an equality.
private theorem tight {p h : Nat} (hp : 0 < p) (r v : Nat → Nat)
    (pr : ∀ t, r (t+p) = r t) (pv : ∀ t, v (t+p) = v t)
    (le : ∀ t, r (t+1) + v (t+1) ≤ r (t+h) + v t) (t : Nat) :
    r (t+1) + v (t+1) = r (t+h) + v t := by
  have slide (a n : Nat) :
      spanR r (a+1) n + r a = spanR r a n + r (a+n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [spanR]
      rw [show a+1+n = a+n+1 by omega, show a+(n+1) = a+n+1 by omega]
      omega
  have perSpan (a n : Nat) : spanR r (a+p) n = spanR r a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [spanR]
      rw [ih, Nat.add_right_comm a p n, pr]
  let z (a : Nat) : Int := (v a : Int) + (r a : Int) - (spanR r a h : Int)
  have dec (a : Nat) : z (a+1) ≤ z a := by
    have hs := slide a h
    have hl := le a
    dsimp [z]
    omega
  have ret : z (t+p) = z t := by dsimp [z]; rw [pv, pr, perSpan]
  have back : z (t+p) ≤ z (t+1) := by
    have mono (a b : Nat) (ab : a ≤ b) : z b ≤ z a := by
      induction ab with
      | refl => exact Int.le_refl _
      | step _ ih => exact Int.le_trans (dec _) ih
    exact mono _ _ (by omega)
  rw [ret] at back
  have ht := le t
  have hs := slide t h
  dsimp [z] at back
  omega

theorem quiet_pair {p h : Nat} {w x y : Bits} (hp : 0 < p) (pw : Per p w)
    (px : Per p x) (py : Per p y) (vx : Valid w x) (vy : Valid w y)
    (shift : ∀ t, xor (x (t+h)) (y (t+h)) = w (t+1))
    (a : Nat) (u0 : w (a+h) = false) (u1 : w (a+h+1) = false)
    (u2 : w (a+h+2) = true) (u3 : w (a+h+3) = false)
    (b0 : w (a+1) = false) (b1 : w (a+2) = true) (b3 : w (a+4) = false) :
    y (a+h) = false ∧ y (a+h+3) = false := by
  let r (t : Nat) := rise (w t) (w (t+1))
  let v (t : Nat) := mass (w (t+h)) (x (t+h)) (y (t+h))
  have pr (t : Nat) : r (t+p) = r t := by
    dsimp [r]
    rw [Nat.add_right_comm t p 1, pw, pw]
  have pv (t : Nat) : v (t+p) = v t := by
    dsimp [v]
    rw [Nat.add_right_comm t p h, pw, px, py]
  have le (t : Nat) : r (t+1) + v (t+1) ≤ r (t+h) + v t := by
    have s := stepCost _ _ _ _ _ _ (vx.1 (t+h)) (vy.1 (t+h))
      (vx.1 (t+h+1)) (vy.1 (t+h+1)) (vx.2 (t+h)) (vy.2 (t+h))
    rw [shift t, Nat.add_right_comm t h 1, shift (t+1)] at s
    dsimp [r,v]
    rw [Nat.add_right_comm t h 1]
    exact s
  have calm : ∀ i j : Bool, 1 ≤ mass false i j → j = false := by decide
  constructor
  · have s := tight hp r v pr pv le a
    dsimp [r,v] at s
    rw [Nat.add_right_comm a 1 h, b0, b1, u0, u1] at s
    apply calm (x (a+h))
    rw [show rise false true = 1 by decide, show rise false false = 0 by decide] at s
    omega
  · have s := tight hp r v pr pv le (a+2)
    dsimp [r,v] at s
    rw [show a+2+1+h = a+h+3 by omega, Nat.add_right_comm a 2 h,
        show a+2+1+1 = a+4 by omega, b3, u2, u3] at s
    apply calm (x (a+h+3))
    have z : ∀ c : Bool, rise c false = 0 := by decide
    rw [z, z] at s
    have m : ∀ i j : Bool, mass true i j = 1 := by decide
    rw [m] at s
    omega

end Align
end

/-! ## Windows -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge
namespace Align
set_option autoImplicit false

def Tail (T p : Nat) : Prop := ∀ t, T ≤ t → center (t+p) = center t

def band (H p t : Nat) : Prop := H ≤ t+p+2 ∧ t ≤ H+3
def both (H p t : Nat) : Prop := band H p t ∨ band (2*H) p t

theorem many {T p : Nat} (ht : Tail T p) (n t : Nat) (a : T ≤ t) :
    center (t+p*n) = center t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ht _ (by omega), ih]

theorem echo_shift {s : Nat} {w : Bits} (ht : Per s w) (k t : Nat)
    (a : 2^k ≤ t+1) : echo w k (t+s) = echo w k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := Nat.pow_succ 2 k
    rw [echo, echo, ih (by omega),
        show t+s+1-2^(k+1) = (t+1-2^(k+1))+s by omega, ht]

theorem echo_match {T top S : Nat} {w : Bits} (hs : ∀ t, T ≤ t → t ≤ top → w (t+S) = center t)
    (k t : Nat) (a : T+2^k ≤ t+1) (b : t ≤ top) : echo w k (t+S) = echo center k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := Nat.pow_succ 2 k
    have hpos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    rw [echo, echo, ih (by omega), show t+S+1-2^(k+1) = (t+1-2^(k+1))+S by omega,
      hs _ (by omega) (by omega)]

def gate (t : Nat) := center t || cell t 1

theorem gate_valid : Valid center gate := by
  constructor
  · intro t e
    simp [gate,e]
  · intro t e _ h
    have u : cell t 1 = true := by simpa [gate,e] using h
    have q : cell (t+1) 1 = rule (center t) (cell t 1) (cell t 2) := rfl
    simp [gate,q,u,e,rule]

theorem gate_eq (t : Nat) : gate t = xor (center (t+1)) (row t 1) := by
  have h : row t 1 = xor (center (t+1)) (gate t) := cell_left t 0
  rw [h]
  cases center (t+1) <;> cases gate t <;> rfl

theorem gate_echo (k t : Nat) (lo : 2^k ≤ t+1) (hi : t+1 < 2^(k+1)) :
    gate t = xor (xor (center (t+1)) (residual t)) (echo center k t) := by
  rw [gate_eq, ← lin_echo k t lo hi]
  unfold residual
  cases center (t+1) <;> cases row t 1 <;> cases lin t 1 <;> rfl

def model (w B : Bits) (S k t : Nat) :=
  xor (xor (w (t+S+1)) (B t)) (echo w k (t+S))

theorem model_per {p S : Nat} {w : Bits} (pw : Per p w) (k : Nat) (hs : 2^k ≤ S)
    {B : Bits} (hb : Per p B) : Per p (model w B S k) := by
  intro t
  unfold model
  rw [hb, Nat.add_right_comm t p S, Nat.add_right_comm (t+S) p 1,
      pw, echo_shift pw k (t+S) (by omega)]

theorem previous {S T k t top : Nat} {w B : Bits}
    (hs : ∀ t, T ≤ t → t ≤ top → w (t+S) = center t) (hr : B t = residual t)
    (lo : T+2^k ≤ t+1) (hi : t+1 < 2^(k+1)) (h : t+1 ≤ top) :
    model w B S k t = gate t := by
  unfold model
  rw [hr, Nat.add_right_comm t S 1, hs _ (by omega) h, echo_match hs k t lo (by omega),
      gate_echo k t (by omega) hi]

theorem birth {S T k a j top : Nat} {w B : Bits}
    (hs : ∀ t, T ≤ t → t ≤ top → w (t+S) = center t) (hr : B (a+j) = residual (a+j))
    (ha : a+1=2^(k+1)) (lo : T+2^k ≤ a+1) (hj : j ≤ 4) (ha4 : 4 ≤ a) (hi : a+5 ≤ top) :
    xor (model w B S k (a+j)) (gate (a+j)) = center j := by
  have p := Nat.pow_succ 2 (k+1)
  unfold model
  rw [hr, Nat.add_right_comm (a+j) S 1, hs _ (by omega) (by omega),
      echo_match hs k (a+j) (by omega) (by omega), gate_echo (k+1) (a+j) (by omega) (by omega),
      echo, show a+j+1-2^(k+1) = j by omega]
  exact (show ∀ x y z : Bool, xor (xor x y) (xor x (xor y z)) = z by decide) _ _ _

theorem per_many {p : Nat} {f : Bits} (pf : Per p f) (n t : Nat) :
    f (t+p*n) = f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, ← Nat.add_assoc, pf, ih]

theorem cover_period {w x : Bits} {p : Nat} (hp : 0 < p) (pw : Per p w) (px : Per p x)
    (b : Nat) (hw : ∀ t, b ≤ t → t ≤ b+p → w t = center t)
    (hx : ∀ t, b ≤ t → t ≤ b+p → x t = gate t) : Valid w x := by
  have cover (t : Nat) : ∃ s, b ≤ s ∧ s < b+p ∧ w t = w s ∧ w (t+1) = w (s+1) ∧
      x t = x s ∧ x (t+1) = x (s+1) := by
    let n := t+p*b-b
    let s := b+n%p
    have h0 : b ≤ p*b := Nat.le_mul_of_pos_left b hp
    have h1 := Nat.mod_lt n hp
    have rep : t+p*b = s+p*(n/p) := by
      have d := Nat.mod_add_div n p
      dsimp [s]
      have : n+b=t+p*b := by unfold n; omega
      omega
    have fg (f : Bits) (pf : Per p f) (i : Nat) : f (t+i) = f (s+i) := by
      rw [← per_many pf b (t+i), Nat.add_right_comm t i, rep,
          Nat.add_right_comm s _ i, per_many pf]
    exact ⟨s,by unfold s; omega, by unfold s; omega,fg w pw 0,fg w pw 1,fg x px 0,fg x px 1⟩
  constructor
  · intro t
    obtain ⟨s,h1,h2,c,_,d,_⟩ := cover t
    rw [c,d,hw s h1 (by omega),hx s h1 (by omega)]
    exact gate_valid.1 s
  · intro t
    obtain ⟨s,h1,h2,c,c',d,d'⟩ := cover t
    rw [c,c',d,d',hw s h1 (by omega),hx s h1 (by omega),
      hw (s+1) (by omega) (by omega),hx (s+1) (by omega) (by omega)]
    exact gate_valid.2 s

theorem profile_valid {T p S k a top : Nat} {w B : Bits} (hp : 0 < p)
    (pw : Per p w) (hS : Per S w) (hs : ∀ t, T ≤ t → t ≤ top → w (t+S) = center t)
    (high : 2^k ≤ S) (hb : Per p B) (hr : ∀ t, band (a+1) p t → B t = residual t)
    (ha : a+1=2^(k+1)) (lo : T+2^k+p+2 ≤ a+1) (hi : a+5 ≤ top) :
    Valid w (model w B S k) := by
  apply cover_period hp pw (model_per pw k high hb) (a-p-1)
  · intro t h1 h2
    exact (hS t).symm.trans (hs t (by omega) (by omega))
  · intro t h1 h2
    exact previous hs (hr t ⟨by omega,by omega⟩) (by omega) (by omega) (by omega)

def Pattern (w : Bits) (a : Nat) : Prop :=
  w a = false ∧ w (a+1) = false ∧ w (a+2) = true ∧ w (a+3) = false ∧ w (a+4) = false

theorem pattern {a : Nat} {w x : Bits} (vx : Valid w x)
    (hw : ∀ j, j ≤ 4 → w (a+j) = center (a+j))
    (births : ∀ j, j ≤ 4 → xor (x (a+j)) (gate (a+j)) = center j) :
    Pattern w a := by
  have white (j : Nat) (hj : j ≤ 4) (hc : center j = true) : w (a+j) = false := by
    have d := births j hj
    cases h : w (a+j) with
    | false => rfl
    | true =>
      rw [vx.1 _ h,gate_valid.1 _ ((hw j hj).symm.trans h),hc] at d
      contradiction
  have c0 := white 0 (by decide) (by decide)
  have c1 := white 1 (by decide) (by decide)
  have c3 := white 3 (by decide) (by decide)
  have c4 := white 4 (by decide) (by decide)
  refine ⟨c0,c1,?_,c3,c4⟩
  cases c2 : w (a+2) with
  | true => rfl
  | false =>
    have h := vx.2 (a+1) c1 c2
    have i := vx.2 (a+2) c2 c3
    have j := gate_valid.2 (a+1) ((hw 1 (by decide)).symm.trans c1) ((hw 2 (by decide)).symm.trans c2)
    have l := gate_valid.2 (a+2) ((hw 2 (by decide)).symm.trans c2) ((hw 3 (by decide)).symm.trans c3)
    have d1 := births 1 (by decide)
    have d2 := births 2 (by decide)
    have d3 := births 3 (by decide)
    have mid : ∀ x y u v : Bool, (x=true → y=true) → (u=true → v=true) →
        xor x u = true → xor y v = false → y = true ∧ v = true := by decide
    obtain ⟨m,n⟩ := mid _ _ _ _ h j d1 d2
    rw [i m,l n] at d3
    exact Bool.noConfusion d3

theorem latch (t : Nat) (on : cell t 1 = true) :
    cell (t+1) 1 = !(center t) := by
  show rule (center t) (cell t 1) (cell t 2) = _
  rw [on]
  cases center t <;> rfl

theorem impossible {a : Nat} {w y : Bits} (hw : ∀ j, j ≤ 4 → w (a+j) = center (a+j))
    (pat : Pattern w a) (q : y a = false ∧ y (a+3) = false)
    (hy : ∀ j, j ≤ 4 → xor (y (a+j)) (gate (a+j)) = center j) : False := by
  obtain ⟨u0,u1,u2,u3,_⟩ := pat
  have e0 := (hw 0 (by decide)).symm.trans u0
  have e1 := (hw 1 (by decide)).symm.trans u1
  have e2 := (hw 2 (by decide)).symm.trans u2
  have e3 := (hw 3 (by decide)).symm.trans u3
  have h0 : cell a 1 = true := by
    have h : xor (y a) (gate a) = true := hy 0 (by decide)
    rw [q.1,gate,show center a = false from e0] at h
    simpa using h
  have h3 : cell (a+3) 1 = true := by
    have h : xor (y (a+3)) (gate (a+3)) = true := hy 3 (by decide)
    rw [q.2,gate,e3] at h
    simpa using h
  have s := latch a h0
  rw [show center a = false from e0] at s
  have s' := latch (a+1) s
  rw [e1] at s'
  have s'' := latch (a+2) s'
  rw [e2] at s''
  exact Bool.noConfusion (h3.symm.trans s'')

end Align
end

/-! ## Transfer -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge
namespace Align
set_option autoImplicit false

/-- The local -1 identity behind the pair-echo proposal does hold on the dot. -/
theorem pair_step (t : Nat) :
    row (t+1) 1 = xor (row t 2) (xor (row t 1) (center t && center (t+1))) := by
  have middle : center (t+1) = rule (row t 1) (center t) (cell t 1) := rfl
  rw [middle, row_step t 0, show row t 0 = center t by rfl]
  exact (show ∀ a b c d : Bool, rule a b c =
    xor a (xor b (c && rule b c d)) by decide) _ _ _ _

/-- Both Three.west and Full.west would impose this equality at time 3. -/
theorem wrong_west : cell 4 (-2) ≠ xor (cell 3 (-3)) (cell 3 (-1)) := by decide

/-- Pair echoes at 1,2,4 with zero extension are complete up to tick 7. -/
def previousPair (t d : Nat) : Bool :=
  if d ≤ t then center (t-d) && center (t-d+1) else false

def pairSum (t : Nat) := xor (xor (previousPair t 1) (previousPair t 2)) (previousPair t 4)

/-- The hybrid output happens to agree at the first five dates, then fails. -/
theorem at_five : (∀ t : Fin 5, cell t.val (-1) = pairSum t.val) ∧
    cell 5 (-1) = true ∧ pairSum 5 = false := by decide

end Align
end

/-! ## Runs -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge
namespace Align
set_option autoImplicit false

/-- Exposed east difference. When the centers agree and are black it vanishes. -/
def eastDiff (d t : Nat) := xor (gate t) (gate (t+d))
def westTwo (d t : Nat) := xor (row t 2) (row (t+d) 2)
def sameC (d t : Nat) : Prop := center t = center (t+d)

theorem west_read (t : Nat) :
    row t 2 = xor (xor (gate t) (gate (t+1)))
      (xor (center (t+2)) (!center t && center (t+1))) := by
  rw [gate_eq,gate_eq,pair_step]
  exact (show ∀ a b c d e : Bool, b =
    xor (xor (xor d a) (xor e (xor b (xor a (c && d))))) (xor e (!c && d))
      by decide) _ _ _ _ _

/-- Exact two-tick failure test. It holds at every age and every lag. -/
theorem ride (d t : Nat) (h : sameC d t) (j : sameC d (t+1)) :
    sameC d (t+2) ↔ westTwo d t = xor (eastDiff d t) (eastDiff d (t+1)) := by
  unfold sameC at *
  unfold westTwo eastDiff
  rw [west_read,west_read,Nat.add_right_comm t d 1,Nat.add_right_comm t d 2,← h,← j]
  exact (show ∀ a b c x y z i : Bool, c = z ↔
    xor (xor (xor a b) (xor c i)) (xor (xor x y) (xor z i)) =
      xor (xor a x) (xor b y) by decide) _ _ _ _ _ _ _

def hits (d t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if westTwo d t then 1 else 0) + hits d (t+1) n

/-- Number of switches still possible until both exposed gates are high. -/
def Remaining (x y : Bool) (k : Nat) : Prop :=
  if x then (if y then k=0 else k=1)
  else (if y then k=1 else k=0 ∨ k=2)

private theorem back (x y u v : Bool) (k : Nat)
    (a : x=true → u=true) (b : y=true → v=true) (ok : Remaining u v k) :
    Remaining x y ((if xor (xor x y) (xor u v) then 1 else 0)+k) := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [Remaining] at * <;> omega

theorem white_suffix (d t n : Nat)
    (hc : ∀ i, i ≤ n+1 → sameC d (t+i))
    (hw : ∀ i, i < n → center (t+i) = false)
    (endB : center (t+n) = true) :
    Remaining (gate t) (gate (t+d)) (hits d t n) := by
  induction n generalizing t with
  | zero =>
    have h := hc 0 (by omega)
    unfold sameC at h
    simp at endB h
    simp [hits,Remaining,gate,endB,← h]
  | succ n ih =>
    have l : sameC d t := hc 0 (by omega)
    have m : sameC d (t+1) := hc 1 (by omega)
    have r : sameC d (t+2) := hc 2 (by omega)
    have z : center t = false := hw 0 (by omega)
    have zz := (show center t = center (t+d) from l).symm.trans z
    have latch0 (s : Nat) (off : center s = false) :
        gate s = true → gate (s+1) = true := by
      cases e : center (s+1) with
      | false => exact gate_valid.2 _ off e
      | true => exact fun _ => gate_valid.1 _ e
    have nxt := ih (t+1) (fun i hi => by rw [show t+1+i=t+(i+1) by omega]; exact hc _ (by omega))
      (fun i hi => by rw [show t+1+i=t+(i+1) by omega];exact hw _ (by omega))
      (by rw [show t+1+n=t+(n+1) by omega];exact endB)
    rw [hits,(ride d t l m).mp r]
    unfold eastDiff
    apply back _ _ _ _ _ (latch0 t z) _ nxt
    rw [Nat.add_right_comm t 1 d]
    exact latch0 _ zz

/-- A complete white run flanked by two black dates, plus one further
    matched reading. Differences at -2 during the transitions from the
    first black up to (excluding) the last black occur zero or twice. -/
theorem zero_or_two (d t n : Nat)
    (hc : ∀ i, i ≤ n+2 → sameC d (t+i))
    (first : center t = true)
    (white : ∀ i, i < n → center (t+1+i) = false)
    (last : center (t+1+n) = true) :
    hits d t (n+1) = 0 ∨ hits d t (n+1) = 2 := by
  have l : sameC d t := hc 0 (by omega)
  have m : sameC d (t+1) := hc 1 (by omega)
  have r : sameC d (t+2) := hc 2 (by omega)
  have rem := white_suffix d (t+1) n
    (fun i hi => by rw [show t+1+i=t+(i+1) by omega]; exact hc _ (by omega)) white last
  have st : eastDiff d t = false := by
    unfold eastDiff
    rw [gate_valid.1 _ first,gate_valid.1 _ ((show center t = center (t+d) from l).symm.trans first)]
    rfl
  rw [hits,(ride d t l m).mp r,st]
  unfold eastDiff
  cases a : gate (t+1) <;> cases b : gate (t+1+d) <;> simp [Remaining,a,b] at * <;> omega

/-- Computable on the western half from cell -2 and the supplied clock. -/
def marker (t : Nat) : Bool :=
  xor (row t 2) (xor (center (t+2)) (center t || center (t+1)))

/-- The equality takes place in the naturals. It holds without periodicity. -/
theorem account (t : Nat) :
    (marker t).toNat + (gate t).toNat =
    (center t).toNat + (gate (t+1)).toNat := by
  have hi := gate_valid.1 t
  have latch : center t=false → gate t=true → gate (t+1)=true := by
    intro h m
    cases e : center (t+1) with
    | false => exact gate_valid.2 _ h e m
    | true => exact gate_valid.1 _ e
  unfold marker
  rw [west_read]
  exact (show ∀ a b c d e : Bool, (c=true → a=true) →
     (c=false → a=true → b=true) →
      (xor (xor (xor a b) (xor e (!c && d))) (xor e (c || d))).toNat + a.toNat =
      c.toNat + b.toNat by decide) _ _ _ _ _ hi latch

def tally (f : Bits) (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (f t).toNat + tally f (t+1) n

theorem all_intervals (t n : Nat) :
    tally marker t n + (gate t).toNat =
    tally center t n + (gate (t+n)).toNat := by
  induction n generalizing t with
  | zero => simp [tally]
  | succ n ih =>
    have q := ih (t+1)
    have step := account t
    rw [tally,tally,show t+(n+1)=t+1+n by omega]
    omega

theorem white_tally (t n : Nat) (h : ∀ i, i<n → center (t+i)=false) :
    tally center t n = 0 := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    have z : center t = false := h 0 (by omega)
    rw [tally,z,ih (t+1)]
    · rfl
    · intro i hi
      rw [show t+1+i=t+(i+1) by omega]
      exact h _ (by omega)

/-- Every complete black return [t,t+n+1) contains precisely one marker. -/
theorem one_per_return (t n : Nat) (first : center t = true)
    (white : ∀ i, i < n → center (t+1+i) = false)
    (last : center (t+1+n) = true) : tally marker t (n+1) = 1 := by
  have q := all_intervals t (n+1)
  have val : tally center t (n+1) = 1 := by
    rw [tally,white_tally _ _ white,first]
    rfl
  rw [gate_valid.1 t first,show t+(n+1)=t+1+n by omega,gate_valid.1 _ last,
      val] at q
  simpa using q

end Align
end

/-! ## Lock -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge
namespace Align
set_option autoImplicit false

/-- Two independent Rule 30 halves, forced by the same candidate sequence. -/
def west (u : Bits) : Nat → Nat → Bool
  | t, 0 => u t
  | 0, _+1 => false
  | t+1, i+1 => rule (west u t (i+2)) (west u t (i+1)) (west u t i)

def east (u : Bits) : Nat → Nat → Bool
  | t, 0 => u t
  | 0, _+1 => false
  | t+1, i+1 => rule (east u t i) (east u t (i+1)) (east u t (i+2))

def mask (u : Bits) (t : Nat) := u t || east u t 1
def err (u : Bits) (t : Nat) := xor (west u t 1) (xor (u (t+1)) (mask u t))
def fromWest (u : Bits) (t : Nat) :=
  xor (west u t 2) (xor (u (t+2)) (u t || u (t+1)))
def fromEast (u : Bits) (t : Nat) := xor (u t) (xor (mask u t) (mask u (t+1)))

theorem east_account (u : Bits) (t : Nat) :
    (fromEast u t).toNat + (mask u t).toNat = (u t).toNat + (mask u (t+1)).toNat := by
  have h : east u (t+1) 1 = rule (u t) (east u t 1) (east u t 2) := by
    rw [east, show east u t 0 = u t by rw [east]]
  unfold fromEast mask
  rw [h]
  exact (show ∀ a b c d : Bool,
    (xor a (xor (a || b) (c || rule a b d))).toNat + (a || b).toNat =
      a.toNat + (c || rule a b d).toNat by decide) _ _ _ _

theorem east_interval (u : Bits) (t n : Nat) :
    tally (fromEast u) t n + (mask u t).toNat =
    tally u t n + (mask u (t+n)).toNat := by
  induction n generalizing t with
  | zero => simp [tally]
  | succ n ih =>
    have q := ih (t+1)
    have step := east_account u t
    rw [tally,tally,show t+(n+1)=t+1+n by omega]
    omega

theorem one_east (u : Bits) (t n : Nat) (first : u t = true)
    (white : ∀ i, i<n → u (t+1+i) = false) (last : u (t+1+n) = true) :
    tally (fromEast u) t (n+1) = 1 := by
  have z : ∀ b m : Nat, (∀ i, i<m → u (b+i) = false) → tally u b m = 0 := by
    intro b m
    induction m generalizing b with
    | zero => intro; rfl
    | succ m ih =>
      intro h
      have off : u b = false := h 0 (by omega)
      rw [tally,off,ih (b+1)]
      · rfl
      · intro i hi
        rw [show b+1+i=b+(i+1) by omega]
        exact h _ (by omega)
  have val : tally u t (n+1) = 1 := by rw [tally,z _ _ white,first];rfl
  have q := east_interval u t (n+1)
  rw [val,show t+(n+1)=t+1+n by omega] at q
  simpa [mask,first,last] using q

/-- Exact feedback even AFTER a forced history has left the real orbit. -/
theorem feedback (u : Bits) (t : Nat) :
    xor (fromWest u t) (fromEast u t) =
    xor (err u (t+1)) (!u t && err u t) := by
  have h : west u (t+1) 1 = rule (west u t 2) (west u t 1) (u t) := by
    rw [west, show west u t 0 = u t by rw [west]]
  unfold fromWest fromEast err
  rw [h]
  unfold mask
  exact (show ∀ a b c d e f g : Bool,
    xor (xor a (xor e (c || d))) (xor c (xor (c || f) (d || g))) =
    xor (xor (rule a b c) (xor e (d || g))) (!c && xor b (xor d (c || f))) by decide)
    _ _ _ _ _ _ _

theorem paired_iff (u : Bits) (t : Nat) (ok : err u t = false) :
    fromWest u t = fromEast u t ↔ err u (t+1) = false := by
  have h := feedback u t
  simp [ok] at h
  rw [← h]
  cases fromWest u t <;> cases fromEast u t <;> decide

theorem follow (u : Bits) (t : Nat) (prefixOk : ∀ i, i ≤ t → u i = center i) :
    ∀ m, west u t m = row t m ∧ east u t m = cell t (m:Int) := by
  induction t with
  | zero =>
    intro m
    cases m with
    | zero => exact ⟨prefixOk 0 (by omega),prefixOk 0 (by omega)⟩
    | succ i =>
      rw [west,east,row_out _ _ (by omega)]
      simp [cell]; omega
  | succ t ih =>
    intro m
    cases m with
    | zero => exact ⟨prefixOk _ (by omega),prefixOk _ (by omega)⟩
    | succ i =>
      have a := ih (fun j l => prefixOk j (by omega))
      constructor
      · rw [west,row_step,(a _).1,(a _).1,(a _).1]
      · rw [east,cell,(a _).2,(a _).2,(a _).2]
        congr 2 <;> omega

theorem next_iff (u : Bits) (t : Nat) (prefixOk : ∀ i, i ≤ t → u i = center i) :
    err u t = false ↔ u (t+1) = center (t+1) := by
  have h := follow u t prefixOk 1
  have step : center (t+1) = rule (row t 1) (center t) (cell t 1) := rfl
  unfold err mask
  rw [h.1,h.2,prefixOk t (by omega),step]
  exact (show ∀ a b c d : Bool, xor a (xor b (c || d)) = false ↔ b = rule a c d by decide)
    _ _ _ _

/-- At a first failure of the proposed clock, the first unequal marker
    occurs one step before the incompatible update. -/
theorem first_iff (u : Bits) (t : Nat) (h : ∀ i, i ≤ t+1 → u i = center i) :
    fromWest u t = fromEast u t ↔ u (t+2) = center (t+2) := by
  have s := (next_iff u t (fun i l => h i (by omega))).mpr (h _ (by omega))
  exact (paired_iff u t s).trans (next_iff u (t+1) h)

theorem unique_history (u : Bits) (a : u 0 = true) (b : u 1 = true) :
    (∀ t, fromWest u t = fromEast u t) ↔ u = center := by
  constructor
  · intro matchAll
    have prefixOk (t : Nat) : ∀ i, i ≤ t+1 → u i = center i := by
      induction t with
      | zero =>
        intro i hi
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        · exact a
        · exact b
      | succ t ih =>
        intro i hi
        by_cases small : i ≤ t+1
        · exact ih i small
        rw [show i=t+2 by omega]
        exact (first_iff u t ih).mp (matchAll t)
    exact funext fun t => prefixOk t t (by omega)
  · rintro rfl t
    exact (first_iff center t (fun _ _ => rfl)).mpr rfl

/-- A specification of the whole P1 obligation, with both white exteriors.
    This equivalence alone supplies neither direction as an unconditional result. -/
theorem problem1_iff :
    Problem1 ↔ ∀ u : Bits, u 0 = true → u 1 = true → EventuallyPeriodic u →
      ∃ t, fromWest u t ≠ fromEast u t := by
  constructor
  · intro h u a b ep
    apply Classical.byContradiction
    intro no
    have m : ∀ t, fromWest u t = fromEast u t := by
      intro t
      exact Classical.byContradiction fun ne => no ⟨t,ne⟩
    exact h ((unique_history u a b).mp m ▸ ep)
  · intro h ep
    obtain ⟨t,ne⟩ := h center rfl rfl ep
    exact ne ((unique_history center rfl rfl).mpr rfl t)

end Align
end

/-! ## Deadline -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge
namespace Align
set_option autoImplicit false

/-- Propagate agreement of a triangular strip one site farther west. -/
theorem back_triangle (a d N : Nat)
    (clock : ∀ i, i ≤ N → sameC d (a+i))
    (head : ∀ i, i < N → row (a+i) 1 = row (a+i+d) 1) (m : Nat) :
    (∀ i, i+m ≤ N → row (a+i) m = row (a+i+d) m) ∧
    (∀ i, i+m < N → row (a+i) (m+1) = row (a+i+d) (m+1)) := by
  induction m with
  | zero => exact ⟨clock,head⟩
  | succ m ih =>
    refine ⟨fun i h => ih.2 i (by omega),?_⟩
    intro i h
    have u := ih.2 (i+1) (by omega)
    rw [← Nat.add_assoc a i 1,Nat.add_right_comm (a+i) 1 d,row_step,row_step,
        ih.1 i (by omega),ih.2 i (by omega)] at u
    exact (show ∀ b c e f : Bool, rule b e f = rule c e f → b=c by decide) _ _ _ _ u

/-- A common black date anchors the gate. Equal markers would then
    synchronize the gate until the end of their agreement. -/
theorem anchored (a d n : Nat) (on : center a = true)
    (clock : ∀ i, i ≤ n → sameC d (a+i))
    (agree : ∀ i, i<n → marker (a+i) = marker (a+i+d)) :
    gate (a+n) = gate (a+n+d) := by
  induction n with
  | zero =>
    have h : center a = center (a+d) := clock 0 (by omega)
    exact (gate_valid.1 a on).trans (gate_valid.1 _ (h.symm.trans on)).symm
  | succ n ih =>
    have prev := ih (fun i hi => clock i (by omega)) (fun i hi => agree i (by omega))
    have u := account (a+n)
    have v := account (a+n+d)
    have c : center (a+n) = center (a+n+d) := clock n (by omega)
    rw [agree n (by omega), c,prev] at u
    rw [← Nat.add_assoc a n 1,Nat.add_right_comm (a+n) 1 d]
    have eq : (gate (a+n+1)).toNat = (gate (a+n+d+1)).toNat := by omega
    exact (show ∀ x y : Bool, x.toNat=y.toNat → x=y by decide) _ _ eq

/-- Unconditional, finite and tied to the actual singleton. Either the clock
    breaks or a marker moves before the later left corner can be copied. -/
theorem deadline (a d : Nat) (hd : 0 < d) (on : center a = true) :
    (∃ i, i ≤ a+d ∧ ¬ sameC d (a+i)) ∨
    (∃ i, i+1 < a+d ∧ marker (a+i) ≠ marker (a+i+d)) := by
  classical
  by_cases fail : ∃ i, i ≤ a+d ∧ ¬ sameC d (a+i)
  · exact .inl fail
  right
  apply Classical.byContradiction
  intro no
  have clock (i : Nat) (hi : i ≤ a+d) : sameC d (a+i) :=
    Classical.byContradiction fun bad => fail ⟨i,hi,bad⟩
  have head (i : Nat) (hi : i < a+d) : row (a+i) 1 = row (a+i+d) 1 := by
    have g := anchored a d i on (fun j hj => clock j (by omega))
      (fun j hj => Classical.byContradiction fun bad => no ⟨j,by omega,bad⟩)
    have z := clock (i+1) (by omega)
    unfold sameC at z
    rw [← Nat.add_assoc a i 1,Nat.add_right_comm (a+i) 1 d] at z
    rw [gate_eq,gate_eq,z] at g
    exact (show ∀ x y z : Bool, xor x y = xor x z → y=z by decide) _ _ _ g
  have e := (back_triangle a d (a+d) clock head (a+d)).1 0 (by omega)
  rw [Nat.add_zero, row_out a _ (by omega)] at e
  unfold row at e
  rw [cell_left_edge] at e
  contradiction

/-- Therefore an assumed periodic center would require a change at cell
    -2, at a white phase or a black phase, for every positive period lag. -/
theorem two_back {T p : Nat} (ht : Tail T p) (a d : Nat)
    (ha : T ≤ a) (on : center a = true) (hd : 0 < d) (mult : p ∣ d) :
    ∃ i, i+1 < a+d ∧ marker (a+i) ≠ marker (a+i+d) ∧ row (a+i) 2 ≠ row (a+i+d) 2 := by
  have matchC (t : Nat) (h : a ≤ t) : center t = center (t+d) := by
    obtain ⟨n,hn⟩ := mult
    rw [hn]
    exact (many ht n t (by omega)).symm
  rcases deadline a d hd on with ⟨i,_,bad⟩|⟨i,small,ne⟩
  · exact (bad (matchC _ (by omega))).elim
  · refine ⟨i,small,ne,?_⟩
    intro same
    apply ne
    unfold marker
    rw [same,matchC (a+i+2) (by omega), matchC (a+i) (by omega),
        matchC (a+i+1) (by omega), Nat.add_right_comm (a+i) 1 d, Nat.add_right_comm (a+i) 2 d]

end Align
end

/-! ## Control -/
section
/- An exact infinite, spatially periodic Rule 30 control.
   The quantity here is west XOR truncated center echoes. Without white
   initial west it need not equal the source-only Duhamel sum. -/
namespace OffsetControl
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

-- Columns from x=+1 down to x=-12. Low bit is time zero.
def column : Nat → Nat
  | 0 => 11
  | 1 => 42
  | 2 => 62
  | 3 => 33
  | 4 => 15
  | 5 => 8
  | 6 => 11
  | 7 => 46
  | 8 => 56
  | 9 => 34
  | 10 => 43
  | 11 => 30
  | 12 => 48
  | _ => 38

def value (n : Nat) : Bool := (column (n % 14)).testBit (n / 14)
def cell (t : Nat) (x : Int) : Bool :=
  value (((14 * (t : Int) + 1 - x) % 84).toNat)

theorem table : ∀ i : Fin 84,
    value ((i.val + 14) % 84) =
    xor (value ((i.val + 1) % 84)) (value i.val || value ((i.val + 83) % 84)) := by
  decide

theorem law (t : Nat) (x : Int) :
    cell (t+1) x = xor (cell t (x-1)) (cell t x || cell t (x+1)) := by
  let i : Fin 84 := ⟨((14 * (t : Int) + 1 - x) % 84).toNat, by omega⟩
  have hi : i.val = ((14 * (t : Int) + 1 - x) % 84).toNat := rfl
  have step := table i
  have next : cell (t+1) x = value ((i.val + 14) % 84) := by
    unfold cell
    congr 1
    omega
  have left : cell t (x-1) = value ((i.val + 1) % 84) := by
    unfold cell
    congr 1
    omega
  have right : cell t (x+1) = value ((i.val + 83) % 84) := by
    unfold cell
    congr 1
    omega
  rw [next, left, right]
  exact step

theorem time6 (t : Nat) (x : Int) : cell t x = cell (t%6) x := by
  unfold cell
  congr 1
  omega

theorem space84 (t : Nat) (x : Int) : cell t (x-84) = cell t x := by
  unfold cell
  congr 1
  omega

theorem other_start : cell 0 0 = false ∧ cell 0 (-2) = true ∧ cell 0 1 = true := by
  decide

theorem center (t : Nat) : cell t 0 = (t % 2 == 1) := by
  have h : t%2 = (t%6)%2 := by omega
  rw [time6 t 0, h]
  exact (by decide : ∀ i : Fin 6, cell i.val 0 = (i.val % 2 == 1))
    ⟨t%6, by omega⟩

theorem residue (k : Nat) :
    (2^(k+1) : Nat)%6 = 2 ∨ (2^(k+1) : Nat)%6 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

-- The two prebirth dates t=H-3,H-2 compare with t+H.
theorem same_phase (t H : Nat) (power : H%6=2 ∨ H%6=4)
    (a : H ≤ t+3) (b : t+2 ≤ H) :
    xor (cell t (-1)) (cell (t+H) (-1)) = cell (t+1) 0 := by
  rw [time6 t (-1), time6 (t+H) (-1), time6 (t+1) 0]
  have cases6 :
      (t%6=5 ∧ (t+H)%6=1 ∧ (t+1)%6=0) ∨
      (t%6=0 ∧ (t+H)%6=2 ∧ (t+1)%6=1) ∨
      (t%6=1 ∧ (t+H)%6=5 ∧ (t+1)%6=2) ∨
      (t%6=2 ∧ (t+H)%6=0 ∧ (t+1)%6=3) := by omega
  rcases cases6 with ⟨u,v,z⟩ | ⟨u,v,z⟩ | ⟨u,v,z⟩ | ⟨u,v,z⟩ <;>
    rw [u,v,z] <;> decide

def echoes : Nat → Nat → Bool
  | 0, _ => false
  | k+1, t => xor (echoes k t) (cell (t+1-2^(k+1)) 0)

def residual (k t : Nat) : Bool := xor (cell t (-1)) (echoes k t)

theorem old_echoes (k t u : Nat) (ht : 2^k ≤ t+1) (hu : 2^k ≤ u+1)
    (same : t%2 = u%2) : echoes k t = echoes k u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpow : 2^(k+1) = (2^k : Nat)*2 := Nat.pow_succ _ _
    have eq : echoes k t = echoes k u := ih (by omega) (by omega)
    have modEq : (t+1-2^(k+1))%2 = (u+1-2^(k+1))%2 := by omega
    rw [echoes, echoes, eq, center, center, modEq]

-- At both dates the cutoffs are exact. There is no disagreement at any scale.
theorem matched (k t H : Nat) (hp : H=2^(k+2)) (a : H ≤ t+3) (b : t+2 ≤ H) :
    (2^(k+1) ≤ t+1 ∧ t+1 < 2^(k+2)) ∧
    (2^(k+2) ≤ t+H+1 ∧ t+H+1 < 2^(k+3)) ∧
    residual (k+1) t = residual (k+2) (t+H) := by
  have big : (2^(k+3) : Nat) = 2^(k+2)*2 := Nat.pow_succ _ _
  have half : (2^(k+2) : Nat) = 2^(k+1)*2 := Nat.pow_succ _ _
  have one : (2^(k+1) : Nat) = 2^k*2 := Nat.pow_succ _ _
  have pos : (0 : Nat) < 2^k := Nat.pow_pos (by decide)
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_⟩
  have he := old_echoes (k+1) t (t+H) (by omega) (by omega) (by omega)
  have h6 : H%6=2 ∨ H%6=4 := by
    rw [hp]
    exact residue (k+1)
  have hw := same_phase t H h6 a b
  have last : t+H+1-2^(k+2) = t+1 := by omega
  unfold residual
  rw [show echoes (k+2) (t+H) = xor (echoes (k+1) (t+H)) (cell (t+H+1-2^(k+2)) 0) by rfl,
      last, ← he, ← hw]
  generalize cell t (-1) = p
  generalize cell (t+H) (-1) = q
  generalize echoes (k+1) t = r
  cases p <;> cases q <;> cases r <;> rfl

end OffsetControl
end

/-! ## Shift -/
section
namespace Align
set_option autoImplicit false

/-- Along a residue class the omitted band can swallow at most one
    intermediate date. A change therefore occurs over one or two steps. -/
theorem shorten (R : Nat → Bool) (H L A u v : Nat) (hp : 0 < L) (ha : A ≤ L)
    (hu : H ≤ u+L+2 ∧ u ≤ H+3 ∨ 2*H ≤ u+L+2 ∧ u ≤ 2*H+3)
    (hv : H ≤ v+L+2 ∧ v ≤ H+3 ∨ 2*H ≤ v+L+2 ∧ v ≤ 2*H+3)
    (cover : L+A+2 ≤ H) (same : u%L=v%L) (ne : R u ≠ R v) :
    ∃ t d, (d=L ∨ d=2*L) ∧ H ≤ t+L+2 ∧ t+d ≤ 2*H+3 ∧
      (t ≤ H+3 ∨ H+A ≤ t) ∧ (t+d ≤ H+3 ∨ H+A ≤ t+d) ∧ R t ≠ R (t+d) := by
  let Good (t : Nat) : Prop :=
    H ≤ t+L+2 ∧ t ≤ 2*H+3 ∧ (t ≤ H+3 ∨ H+A ≤ t)
  have gu : Good u := by unfold Good; omega
  have gv : Good v := by unfold Good; omega
  apply Classical.byContradiction
  intro fail
  have hop (t d : Nat) (hd : d=L ∨ d=2*L) (g : Good t) (g' : Good (t+d)) :
      R t = R (t+d) := by
    apply Classical.byContradiction
    exact fun bad => fail ⟨t,d,hd,g.1,g'.2.1,g.2.2,g'.2.2,bad⟩
  have chain (a : Nat) (ga : Good a) (n : Nat) :
      ∀ m ≤ n, Good (a + L*m) → R a = R (a + L*m) := by
    induction n with
    | zero =>
      intro m hm _
      rw [show m = 0 by omega, Nat.mul_zero, Nat.add_zero]
    | succ n ih =>
      intro m hm gy
      by_cases small : m ≤ n
      · exact ih m small gy
      have heq : m = n+1 := by omega
      subst m
      rw [Nat.mul_succ, ← Nat.add_assoc] at gy ⊢
      by_cases mid : Good (a + L*n)
      · exact (ih n (Nat.le_refl _) mid).trans (hop _ L (.inl rfl) mid gy)
      have bad : H+3 < a+L*n ∧ a+L*n < H+A := by
        unfold Good at ga gy mid
        omega
      cases n with
      | zero =>
        rw [Nat.mul_zero,Nat.add_zero] at mid
        exact False.elim (mid ga)
      | succ k =>
        rw [Nat.mul_succ, ← Nat.add_assoc] at bad gy ⊢
        have prev : Good (a + L*k) := by unfold Good at ga ⊢; omega
        rw [show a+L*k+L+L = a+L*k+2*L by omega] at gy ⊢
        exact (ih k (by omega) prev).trans (hop _ (2*L) (.inr rfl) prev gy)
  have connect (a b : Nat) (ga : Good a) (gb : Good b)
      (eq : a%L = b%L) (ord : a/L ≤ b/L) : R a = R b := by
    have decomp : a + L*(b/L - a/L) = b := by
      rw [Nat.mul_sub]
      have mul := Nat.mul_le_mul_left L ord
      have left := Nat.mod_add_div a L
      have right := Nat.mod_add_div b L
      omega
    have link := chain a ga (b/L - a/L) (b/L - a/L) (Nat.le_refl _)
    rw [decomp] at link
    exact link gb
  rcases Nat.le_total (u/L) (v/L) with le | ge
  · exact ne (connect u v gu gv same le)
  · exact ne (connect v u gv gu same.symm ge).symm

end Align
end

/-! ## Spacing -/
section
namespace Align
set_option autoImplicit false

-- Successively discard the top value if it occurs at most once on a tail.
theorem tail_repeat (p b : Nat) (f : Nat → Nat)
    (h : ∀ i, b ≤ i → f i < p) :
    ∃ i j : Nat, b ≤ i ∧ i < j ∧ f i = f j := by
  induction p generalizing b with
  | zero =>
    have impossible := h b (Nat.le_refl b)
    omega
  | succ n ih =>
    by_cases top : ∃ i, b ≤ i ∧ f i = n
    · obtain ⟨i,hi,ei⟩ := top
      by_cases again : ∃ j, i < j ∧ f j = n
      · obtain ⟨j,hj,ej⟩ := again
        exact ⟨i,j,hi,hj,ei.trans ej.symm⟩
      · have reduced : ∀ j, i+1 ≤ j → f j < n := by
          intro j hj
          have hlt := h j (by omega)
          have ne : f j ≠ n := fun e => again ⟨j,by omega,e⟩
          omega
        obtain ⟨u,v,hu,huv,e⟩ := ih (i+1) reduced
        exact ⟨u,v,by omega,huv,e⟩
    · apply ih b
      intro i hi
      have hlt := h i hi
      have ne : f i ≠ n := fun e => top ⟨i,hi,e⟩
      omega

theorem above_index (k : Nat) : k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem grows (k l : Nat) (h : k < l) : (2:Nat)^k < 2^l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [Nat.pow_succ]
    by_cases smaller : k < l
    · have e := ih smaller
      omega
    · have same : k = l := by omega
      have e := above_index l
      rw [same]
      omega

theorem spacing (p min0 : Nat) (hp : 0 < p) :
    ∃ k l : Nat, min0 ≤ 2^k ∧ 8 ≤ 2^k ∧ k < l ∧ 2^k < 2^l ∧ p ∣ (2^l - 2^k) := by
  obtain ⟨k,l,large,kl,same⟩ :=
    tail_repeat p (min0+8) (fun i => 2^i % p) (fun _ _ => Nat.mod_lt _ hp)
  change 2^k % p = 2^l % p at same
  have grow := above_index k
  refine ⟨k,l,by omega,by omega,kl,grows k l kl,?_⟩
  have hk := Nat.mod_add_div (2^k) p
  have hl := Nat.mod_add_div (2^l) p
  refine ⟨2^l/p - 2^k/p,?_⟩
  rw [Nat.mul_sub]
  omega

end Align
end

/-! ## Mismatch -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
namespace Align
set_option autoImplicit false

/-- Two finite windows. The center hypothesis is restricted to a bounded interval. -/
theorem two_windows (T p k H : Nat) (hp : 0 < p) (dim : H=2^(k+1))
    (room : T + 2^k + p + 2 ≤ H) (big : 8 ≤ H)
    (w : Bits) (pw : Per p w)
    (hw : ∀ t, T ≤ t → t ≤ 2*H+4 → w t = center t) :
    ∃ u v, both H p u ∧ both H p v ∧ u%p=v%p ∧ residual u ≠ residual v := by
  classical
  apply Classical.byContradiction
  intro no
  let B : Bits := fun t => decide (∃ u, both H p u ∧ t%p=u%p ∧ residual u = true)
  have pb : Per p B := by
    intro t
    simp [B]
  have exactB (t : Nat) (ht : both H p t) : B t = residual t := by
    by_cases h : residual t = true
    · have yes : ∃ u, both H p u ∧ t%p=u%p ∧ residual u = true := ⟨t,ht,rfl,h⟩
      simp [B,yes,h]
    · have neg : ¬ ∃ u, both H p u ∧ t%p=u%p ∧ residual u = true := by
        rintro ⟨u,hu,he,hb⟩
        exact no ⟨t,u,ht,hu,he,fun eq => h (eq.trans hb)⟩
      simp [B,neg,Bool.eq_false_iff.mpr h]
  let S := p*H
  let a := H-1
  have sz : H ≤ S := Nat.le_mul_of_pos_left H hp
  have ps : Per S w := fun t => per_many pw H t
  have hs (t : Nat) (u : T ≤ t) (v : t ≤ 2*H+4) : w (t+S) = center t :=
    (ps t).trans (hw t u v)
  have d := Nat.pow_succ 2 k
  have d' := Nat.pow_succ 2 (k+1)
  have a1 : a+1=H := by unfold a; omega
  have a2 : a+H+1=2*H := by omega
  have h1 (t : Nat) (h : band (a+1) p t) : B t = residual t :=
    exactB t (.inl (a1 ▸ h))
  have h2 (t : Nat) (h : band (a+H+1) p t) : B t = residual t :=
    exactB t (.inr (a2 ▸ h))
  have vx := profile_valid hp pw ps hs (k:=k) (by omega) pb h1 (by omega) (by omega) (by omega)
  have vy := profile_valid hp pw ps hs (k:=k+1) (by omega) pb h2 (by omega) (by omega) (by omega)
  have bx (j : Nat) (hj : j ≤ 4) :
      xor (model w B S k (a+j)) (gate (a+j)) = center j :=
    birth hs (h1 _ ⟨by omega,by omega⟩) (by omega) (by omega) hj (by omega) (by omega)
  have byy (j : Nat) (hj : j ≤ 4) :
      xor (model w B S (k+1) (a+H+j)) (gate (a+H+j)) = center j :=
    birth hs (h2 _ ⟨by omega,by omega⟩) (by omega) (by omega) hj (by omega) (by omega)
  have pat1 := pattern vx (fun j hj => hw (a+j) (by omega) (by omega)) bx
  have pat2 := pattern vy (fun j hj => hw (a+H+j) (by omega) (by omega)) byy
  have sh (t : Nat) : xor (model w B S k (t+H)) (model w B S (k+1) (t+H)) = w (t+1) := by
    unfold model
    rw [show echo w (k+1) (t+H+S) = xor (echo w k (t+H+S)) (w (t+H+S+1-2^(k+1))) by rfl,show t+H+S+1-2^(k+1)=t+1+S by omega, ps]
    exact (show ∀ x y z : Bool, xor (xor x y) (xor x (xor y z)) = z by decide) _ _ _
  obtain ⟨_,b0,b1,_,b3⟩ := pat1
  have yp := pat2
  obtain ⟨u0,u1,u2,u3,_⟩ := pat2
  have q := quiet_pair hp pw (model_per pw k (by omega) pb)
    (model_per pw (k+1) (by omega) pb) vx vy sh a u0 u1 u2 u3 b0 b1 b3
  exact impossible (fun j hj => hw (a+H+j) (by omega) (by omega)) yp q byy

/-- The early source aggregate is false at every permitted endpoint. -/
def Clean (A t : Nat) : Prop :=
  A ≤ t ∧ residual t = late A (t-A) 1

theorem cleaned (q k H t : Nat) (hq : 0 < q) (dim : H=2^(k+1))
    (lo : 2^k + 4*q ≤ t) (hi : t ≤ 2*H+3) (good : t ≤ H+3 ∨ H+4*q ≤ t) :
    Clean (4*q) t := by
  refine ⟨by omega,?_⟩
  rcases good with g | g
  · have d := Nat.pow_succ 2 k
    exact late_only q k t hq lo (by omega)
  · exact late_only q (k+1) t hq (by omega) (by omega)

/-- One date works for all positive four-tick cuts up to L simultaneously. -/
def Through (L t : Nat) : Prop :=
  ∀ q : Nat, 0 < q → 4*q ≤ L → Clean (4*q) t

/-- The western event and its two dates are shared by the full and truncated responses. -/
def Event (L t d : Nat) : Prop :=
  (d=L ∨ d=2*L) ∧ Clean L t ∧ Clean L (t+d) ∧ residual t ≠ residual (t+d) ∧
  late L (t-L) 1 ≠ late L (t+d-L) 1 ∧ Through L t ∧ Through L (t+d)

theorem from_clock (T L k H : Nat) (hp : 0 < L) (four : 4 ∣ L) (dim : H=2^(k+1))
    (room : T + 2^k + L + 2 ≤ H) (space : 2^k + L + L + 2 ≤ H) (big : 8 ≤ H)
    (w : Bits) (pw : Per L w)
    (hw : ∀ t, T ≤ t → t ≤ 2*H+4 → w t = center t) :
    ∃ t d, H ≤ t+L+2 ∧ t+d ≤ 2*H+3 ∧ Event L t d := by
  obtain ⟨u,v,hu,hv,hres,hne⟩ := two_windows T L k H hp dim room big w pw hw
  obtain ⟨t,d,hd,lo,hi,gt,gu,dif⟩ :=
    shorten residual H L L u v hp (by omega) hu hv (by omega) hres hne
  obtain ⟨q,rfl⟩ := four
  have ct := cleaned q k H t (by omega) dim (by omega) (by omega) gt
  have cu := cleaned q k H (t+d) (by omega) dim (by omega) hi gu
  refine ⟨t,d,lo,hi,hd,ct,cu,dif,?_,?_,?_⟩
  · rw [← ct.2,← cu.2]
    exact dif
  · intro j pos sm
    exact cleaned j k H t pos dim (by omega) (by omega) (by omega)
  · intro j pos sm
    exact cleaned j k H (t+d) pos dim (by omega) hi (by omega)

end Align
end

/-! ## Actual -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
namespace Align
set_option autoImplicit false

/-- The initial, boundary and update equations uniquely determine the late response. -/
theorem late_unique (A : Nat) (f : Nat → Nat → Bool)
    (init : ∀ i, f 0 i = false) (bound : ∀ n, f n 0 = false)
    (step : ∀ n i, f (n+1) (i+1) = xor (xor (f n (i+2)) (f n i)) (source (A+n) i)) :
    f = late A := by
  funext n i
  induction n generalizing i with
  | zero => rw [init,late]
  | succ n ih =>
    cases i with
    | zero => rw [bound,late]
    | succ i => rw [step,ih,ih,late]

/-- Mismatch in actual center readings of the same phase in one finite interval. -/
def Breaks (p lo hi : Nat) : Prop :=
  ∃ u v, lo ≤ u ∧ u ≤ hi ∧ lo ≤ v ∧ v ≤ hi ∧ u%p=v%p ∧ center u ≠ center v

theorem same_of_tail {T p : Nat} (h : Tail T p) (u v : Nat)
    (a : T ≤ u) (b : T ≤ v) (c : u%p = v%p) : center u = center v := by
  rw [← many h (v/p) u a, ← many h (u/p) v b]
  have hu := Nat.mod_add_div u p
  have hv := Nat.mod_add_div v p
  congr 1
  omega

theorem divisible_per {p L : Nat} {w : Bits} (pw : Per p w) (dp : p ∣ L) :
    Per L w := by
  obtain ⟨n,rfl⟩ := dp
  exact fun t => per_many pw n t

/-- This disjunction is about the actual singleton and bounded dates only.
    No assumption of a periodic tail or a prescribed clock word. -/
theorem finite_alternative (T p L k H : Nat) (_hp : 0 < p) (dp : p ∣ L) (pos : 0 < L)
    (four : 4 ∣ L) (dim : H=2^(k+1))
    (room : T + 2^k + L + 2 ≤ H) (space : 2^k + L + L + 2 ≤ H) (big : 8 ≤ H) :
    Breaks p T (2*H+4) ∨
    ∃ t d, H ≤ t+L+2 ∧ t+d ≤ 2*H+3 ∧ p ∣ d ∧ Event L t d := by
  classical
  by_cases bad : Breaks p T (2*H+4)
  · exact .inl bad
  right
  let w : Bits := fun t => decide (∃ i, T ≤ i ∧ i ≤ 2*H+4 ∧ t%p=i%p ∧ center i = true)
  have pw : Per p w := by
    intro t
    simp [w]
  have hw (t : Nat) (lo : T ≤ t) (hi : t ≤ 2*H+4) : w t = center t := by
    by_cases h : center t = true
    · have yes : ∃ i, T ≤ i ∧ i ≤ 2*H+4 ∧ t%p=i%p ∧ center i = true :=
        ⟨t,lo,hi,rfl,h⟩
      simp [w,yes,h]
    · have neg : ¬ ∃ i, T ≤ i ∧ i ≤ 2*H+4 ∧ t%p=i%p ∧ center i = true := by
        rintro ⟨i,li,ui,hi',val⟩
        exact bad ⟨t,i,lo,hi,li,ui,hi',fun eq => h (eq.trans val)⟩
      simp [w,neg,Bool.eq_false_iff.mpr h]
  obtain ⟨t,d,lo,hi,ev⟩ := from_clock T L k H pos four dim room space big w
    (divisible_per pw dp) hw
  refine ⟨t,d,lo,hi,?_,ev⟩
  rcases ev.1 with h|h
  · exact h.symm ▸ dp
  · rw [h,Nat.mul_comm]
    exact Nat.dvd_mul_right_of_dvd dp 2

theorem power_dvd (k : Nat) (h : 8 ≤ 2^k) : 4 ∣ (2:Nat)^k := by
  cases k with
  | zero => simp at h
  | succ k =>
    cases k with
    | zero => simp at h
    | succ k =>
      exact ⟨2^k,by rw [Nat.pow_succ,Nat.pow_succ]; omega⟩

def DyadicGap (d : Nat) : Prop := ∃ i j : Nat, i < j ∧ d = 2^j - 2^i

theorem scale (T p i j : Nat) (hp : 0 < p) (hi : T ≤ 2^i) (size : 8 ≤ 2^i)
    (ij : i < j) (dp : p ∣ 2^j - 2^i) :
    let L := 2^j - 2^i
    Breaks p T (8*2^j+4) ∨
    ∃ t d, L ≤ t ∧ t+d ≤ 8*2^j+3 ∧ t+d ≤ 16*L+3 ∧ p ∣ d ∧ DyadicGap d ∧ Event L t d := by
  dsimp only
  have dbl : 2*2^i ≤ 2^j := by
    have lt : (2:Nat)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) ij
    rw [Nat.pow_succ] at lt
    omega
  have h4 : 4 ∣ 2^j-2^i := Nat.dvd_sub (power_dvd j (by omega)) (power_dvd i size)
  have dim1 := Nat.pow_succ 2 j
  have dim2 := Nat.pow_succ 2 (j+1)
  have alt := finite_alternative T p (2^j-2^i) (j+1) (4*2^j) hp dp
    (by omega) h4 (by omega) (by omega) (by omega) (by omega)
  rcases alt with b | ⟨t,d,lo,up,div,ev⟩
  · exact .inl (by rw [show 8*2^j+4=2*(4*2^j)+4 by omega];exact b)
  · right
    have range := ev.1
    refine ⟨t,d,by omega,by omega,by omega,div,?_,ev⟩
    rcases range with eq|eq
    · exact ⟨i,j,ij,eq⟩
    · exact ⟨i+1,j+1,by omega,by rw [Nat.pow_succ,Nat.pow_succ];omega⟩

/-- Under any eventual period, arbitrarily late matched phases have differing
    western corrections after removing a common, linearly growing source prefix. -/
theorem aligned (T p : Nat) (hp : 0 < p) (ht : Tail T p) (M : Nat) :
    ∃ L t d, M ≤ L ∧ T ≤ L ∧ L ≤ t ∧ t+d ≤ 16*L+3 ∧
    p ∣ d ∧ DyadicGap d ∧ Event L t d := by
  obtain ⟨i,j,hi,sz,ij,_,dp⟩ := spacing p (M+T) hp
  have dbl : 2*2^i ≤ 2^j := by
    have lt : (2:Nat)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) ij
    rw [Nat.pow_succ] at lt
    omega
  rcases scale T p i j hp (by omega) sz ij dp with bad|⟨t,d,lo,_,up,div,gap,ev⟩
  · obtain ⟨u,v,a,_,b,_,c,ne⟩ := bad
    exact (ne (same_of_tail ht u v a b c)).elim
  · exact ⟨2^j-2^i,t,d,by omega,by omega,lo,up,div,gap,ev⟩

/-- Expanded interface. Both endpoints are fixed BEFORE choosing the cutoff.
    Their centers agree. The difference is in the correction to linear transport. -/
theorem same_phase_witness (T p M : Nat) (hp : 0 < p)
    (ht : ∀ t, T ≤ t → center (t+p) = center t) :
    ∃ L t d i j : Nat, M < L ∧ T ≤ L ∧ L ≤ t ∧ t+d ≤ 16*L+3 ∧
      p ∣ d ∧ i < j ∧ d = 2^j - 2^i ∧ (d=L ∨ d=2*L) ∧
      center t = center (t+d) ∧ residual t ≠ residual (t+d) ∧
      residual t = late L (t-L) 1 ∧ residual (t+d) = late L (t+d-L) 1 ∧
      (∀ q : Nat, 0 < q → 4*q ≤ L →
        residual t = late (4*q) (t-4*q) 1 ∧
        residual (t+d) = late (4*q) (t+d-4*q) 1 ∧
        late (4*q) (t-4*q) 1 ≠ late (4*q) (t+d-4*q) 1) := by
  obtain ⟨L,t,d,ml,tl,lt,ub,dv,⟨i,j,ij,g⟩,hd,ct,cu,ne,_,allA,allB⟩ :=
    aligned T p hp ht (M+1)
  refine ⟨L,t,d,i,j,ml,tl,lt,ub,dv,ij,g,hd,?_,ne,ct.2,cu.2,?_⟩
  · obtain ⟨n,hn⟩ := dv
    rw [hn]
    exact (many (T:=T) (p:=p) ht n t (by omega)).symm
  · intro q pos small
    have x := (allA q pos small).2
    have y := (allB q pos small).2
    refine ⟨x,y,?_⟩
    rw [← x,← y]
    exact ne

end Align
end

/-! ## Prefix -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge
namespace Align
set_option autoImplicit false

/-- Inject exactly the actual nonlinear sources earlier than A, then
    continue homogeneous transport with zero boundary for all later dates. -/
def early (A : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | _+1, 0 => false
  | s+1, i+1 => xor (xor (early A s (i+2)) (early A s i))
                        (if s < A then source s i else false)

theorem prefix_response (A s i : Nat) (h : s ≤ A) :
    early A s i = xor (row s i) (lin s i) := by
  induction s generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i => rw [row_out 0 _ (by omega),lin,early];rfl
  | succ s ih =>
    cases i with
    | zero =>
      rw [early,lin,show row (s+1) 0 = center (s+1) by rfl]
      cases center (s+1) <;> rfl
    | succ i =>
      rw [early, ite_eq_left (show s < A by omega), ih _ (by omega), ih _ (by omega),
          row_step,lin_step]
      exact (show ∀ a b c d e : Bool, xor (xor (xor a d) (xor c e)) (b && !c) =
        xor (rule a b c) (xor d e) by decide) _ _ _ _ _

theorem gap_early (A n i : Nat) : gap A n i = early A (A+n) i := by
  induction n generalizing i with
  | zero => simp [gap,late,prefix_response A A i (Nat.le_refl A)]
  | succ n ih =>
    cases i with
    | zero => rw [at_zero, ← Nat.add_assoc,early]
    | succ i =>
      rw [homogeneous, ih, ih, ← Nat.add_assoc, early,
          ite_eq_right (show ¬ A+n < A by omega)]
      simp

theorem decompose (A t : Nat) (h : A ≤ t) :
    residual t = xor (early A t 1) (late A (t-A) 1) := by
  have eq := gap_early A (t-A) 1
  unfold gap at eq
  rw [Nat.add_sub_of_le h] at eq
  rw [← eq]
  unfold residual
  exact (show ∀ a b : Bool, a = xor (xor a b) b by decide) _ _

theorem clean_iff (A t : Nat) (h : A ≤ t) :
    Clean A t ↔ early A t 1 = false := by
  unfold Clean
  rw [and_iff_right h, decompose A t h]
  exact (show ∀ a b : Bool, xor a b = b ↔ a = false by decide) _ _

/-- This source response is nontrivial on the actual seed. -/
theorem startup : residual 3 = true ∧ early 4 3 1 = true := by
  rw [prefix_response 4 3 1 (by decide)]
  decide

/-- At every eligible scale either the actual center fails the finite clock
    test, or a single pair carries the mismatch for all the indicated cuts.
    For each cut the two earlier responses are individually zero. -/
theorem actual_dates (T p i j : Nat) (hp : 0 < p) (hi : T ≤ 2^i) (size : 8 ≤ 2^i)
    (ij : i < j) (dp : p ∣ 2^j - 2^i) :
    let L := 2^j - 2^i
    Breaks p T (8*2^j+4) ∨
    ∃ t d, T ≤ t ∧ L ≤ t ∧ t+d ≤ 8*2^j+3 ∧ t+d ≤ 16*L+3 ∧
      p ∣ d ∧ DyadicGap d ∧ (d=L ∨ d=2*L) ∧ center t = center (t+d) ∧
      residual t ≠ residual (t+d) ∧
      ∀ q : Nat, 0 < q → 4*q ≤ L →
        early (4*q) t 1 = false ∧ early (4*q) (t+d) 1 = false ∧
        late (4*q) (t-4*q) 1 ≠ late (4*q) (t+d-4*q) 1 := by
  dsimp only
  have dbl : 2*2^i ≤ 2^j := by
    have gt : (2:Nat)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) ij
    rw [Nat.pow_succ] at gt
    omega
  by_cases fail : Breaks p T (8*2^j+4)
  · exact .inl fail
  right
  rcases scale T p i j hp hi size ij dp with b|⟨t,d,lo,hi',ub,dv,gap,hd,_,_,ne,_,ca,cb⟩
  · exact (fail b).elim
  refine ⟨t,d,by omega,lo,hi',ub,dv,gap,hd,?_,ne,?_⟩
  · apply Classical.byContradiction
    intro neC
    apply fail
    refine ⟨t,t+d,by omega,by omega,by omega,by omega,?_,neC⟩
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]
  · intro q pos sm
    have a := ca q pos sm
    have b := cb q pos sm
    refine ⟨(clean_iff _ _ a.1).mp a,(clean_iff _ _ b.1).mp b,?_⟩
    rw [← a.2,← b.2]
    exact ne

end Align
end

/-! ## Offsets -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
namespace Align
set_option autoImplicit false

theorem old_same {T p g : Nat} (ht : Tail T p) (dv : p ∣ g)
    (k t : Nat) (lo : T+2^k ≤ t+1) :
    echo center k (t+g) = echo center k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := Nat.pow_succ 2 k
    obtain ⟨n,rfl⟩ := dv
    rw [echo,echo,ih (by omega),show t+p*n+1-2^(k+1)=t+1-2^(k+1)+p*n by omega,
        many ht n _ (by omega)]

/-- Only the extra echo terms remain after removing the first k terms. -/
def extra (k l u : Nat) := xor (echo center l u) (echo center k u)

/-- Exact old schedule for any two phase-aligned powers. The extra echo
    parity must disagree with the gate difference, in either direction. -/
theorem pre_iff {T p k l H D g t : Nat} (ht : Tail T p) (dv : p ∣ g)
    (dh : H=2^(k+1)) (dd : D=2^(l+1)) (dg : H+g=D)
    (room : T+p ≤ 2^k) (a : H ≤ t+p+1) (b : t+2 ≤ H) :
    residual t ≠ residual (t+g) ↔
      xor (gate t) (gate (t+g)) ≠ extra k l (t+g) := by
  have h := Nat.pow_succ 2 k
  have d := Nat.pow_succ 2 l
  have x := gate_echo k t (by omega) (by omega)
  have y := gate_echo l (t+g) (by omega) (by omega)
  have z := old_same ht dv k t (by omega)
  have same : center (t+g+1) = center (t+1) := by
    obtain ⟨n,rfl⟩ := dv
    rw [Nat.add_right_comm, many ht n _ (by omega)]
  unfold extra
  rw [x,y,z,same]
  exact (show ∀ a b c d e : Bool, b ≠ c ↔
    xor (xor (xor a b) d) (xor (xor a c) e) ≠ xor e d by decide) _ _ _ _ _

/-- One step before a dyadic return to the boundary, exactly one site
    remains in the homogeneous response. The mirror site is zero. -/
theorem near_jump (A n k : Nat) :
    gap A (n+(2^k-1)) 1 = gap A n (2^k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have pow : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    have key := reflect_jump A n k ((2^k:Nat):Int)
    unfold sym at key
    rw [show (((2^k:Nat):Int)).natAbs = 2^k by omega,
        Int.sub_self,Int.natAbs_zero,at_zero,
        show (((2^k:Nat):Int)+((2^k:Nat):Int)).natAbs = 2^(k+1) by rw [Nat.pow_succ];omega] at key
    rw [show n+(2^(k+1)-1)=n+2^k+(2^k-1) by rw [Nat.pow_succ];omega,ih,key]
    simp

theorem outside (A n i : Nat) (hi : A+n < i) : gap A n i = false := by
  induction n generalizing i with
  | zero =>
    unfold gap
    rw [Edge.row_out _ _ hi,Edge.lin_out _ _ hi,late]
    rfl
  | succ n ih =>
    cases i with
    | zero => exact at_zero _ _
    | succ i =>
      rw [homogeneous,ih (i+2) (by omega),ih i (by omega)]
      rfl

/-- All cuts, including the first admissible date and the full old cutoff. -/
theorem before_power (A k t : Nat) (lo : 2^k+A ≤ t+1) (hi : t+2 ≤ 2*2^k) :
    Clean A t := by
  let n := t+1-A-2^k
  have pow : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have key := near_jump A n k
  have e : n+(2^k-1)=t-A := by unfold n;omega
  have out : A+n < 2^k := by unfold n;omega
  rw [outside A n _ out,e,gap,Nat.add_sub_of_le (show A ≤ t by omega)] at key
  exact ⟨by omega, (show ∀ x y : Bool, xor x y = false → x=y by decide) _ _ key⟩

theorem pre_clean {p k l H D g t : Nat}
    (dh : H=2^(k+1)) (dd : D=2^(l+1)) (dg : H+g=D)
    (a : H ≤ t+p+1) (b : t+2 ≤ H) (ne : residual t ≠ residual (t+g))
    (A : Nat) (small : A+p ≤ 2^k) :
    early A t 1 = false ∧ early A (t+g) 1 = false ∧
    late A (t-A) 1 ≠ late A (t+g-A) 1 := by
  have h := Nat.pow_succ 2 k
  have d := Nat.pow_succ 2 l
  have x : Clean A t := before_power A k t (by omega) (by omega)
  have y : Clean A (t+g) := before_power A l (t+g) (by omega) (by omega)
  refine ⟨(clean_iff _ _ x.1).mp x,(clean_iff _ _ y.1).mp y,?_⟩
  rw [← x.2,← y.2]
  exact ne

/-- In the original block, for a clock dividing H and a black date, the
    correction changes at offset H exactly when the next center is black. -/
theorem black_iff {T p k H t : Nat} (ht : Tail T p) (dv : p ∣ H)
    (dh : H=2^(k+1)) (room : T+p ≤ 2^k) (a : H ≤ t+p+1) (b : t+2 ≤ H)
    (on : center t = true) :
    residual t ≠ residual (t+H) ↔ center (t+1) = true := by
  have h := Nat.pow_succ 2 k
  have d := Nat.pow_succ 2 (k+1)
  have y : center (t+H) = true := by
    obtain ⟨n,nh⟩ := dv
    rw [nh, many ht n t (by omega),on]
  rw [pre_iff (l:=k+1) (D:=2*H) ht dv dh (by omega) (by omega) room a b,
      gate_valid.1 _ on,gate_valid.1 _ y,extra,echo,← dh,
      show t+H+1-H = t+1 by omega]
  cases echo center k (t+H) <;> cases center (t+1) <;> decide

/-- If there is a black-black phase, the original P aligned dates suffice
    for every eligible H divisible by P. No phase is chosen in advance. -/
theorem exact_block {T p k H : Nat} (hp : 0 < p) (ht : Tail T p) (dv : p ∣ H)
    (dh : H=2^(k+1)) (room : T+p ≤ 2^k)
    (bb : ∃ r, T ≤ r ∧ center r = true ∧ center (r+1) = true) :
    ∃ t, H ≤ t+p+1 ∧ t+2 ≤ H ∧ residual t ≠ residual (t+H) ∧
      ∀ A : Nat, A+p ≤ 2^k →
        early A t 1 = false ∧ early A (t+H) 1 = false ∧
        late A (t-A) 1 ≠ late A (t+H-A) 1 := by
  obtain ⟨r,s,cr,cr'⟩ := bb
  let b := H-p-1
  let n := r+p*b-b
  let t := b+n%p
  have h := Nat.pow_succ 2 k
  have h0 : b ≤ p*b := Nat.le_mul_of_pos_left b hp
  have h1 := Nat.mod_lt n hp
  have rep : r+p*b = t+p*(n/p) := by
    have z := Nat.mod_add_div n p
    have : n+b=r+p*b := by unfold n; omega
    unfold t
    omega
  have strip : H ≤ t+p+1 ∧ t+2 ≤ H := by unfold t b; omega
  have copy (i : Nat) : center (r+i) = center (t+i) := by
    rw [← many ht b (r+i) (by omega), Nat.add_right_comm r i, rep,
        Nat.add_right_comm t _ i, many ht _ _ (by omega)]
  have ne := (black_iff ht dv dh room strip.1 strip.2
    ((copy 0).symm.trans cr)).mpr ((copy 1).symm.trans cr')
  refine ⟨t,strip.1,strip.2,ne,?_⟩
  have d := Nat.pow_succ 2 (k+1)
  exact pre_clean (l:=k+1) (D:=2*H) dh (by omega) (by omega) strip.1 strip.2 ne

end Align
end

/-! ## Points -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize
namespace Align
set_option autoImplicit false

/-- Reference date for phase t % p in the first p dates starting at b. -/
def anchor (b p t : Nat) := b + (t%p+p*b-b)%p

theorem anchor_phase (b p t : Nat) (hp : 0 < p) :
    b ≤ anchor b p t ∧ anchor b p t < b+p ∧ anchor b p t % p = t%p := by
  have h : b ≤ p*b := Nat.le_mul_of_pos_left b hp
  have bd := Nat.mod_lt (t%p+p*b-b) hp
  refine ⟨by unfold anchor; omega,by unfold anchor; omega,?_⟩
  have step : anchor b p t + p*((t%p+p*b-b)/p) = t%p+p*b := by
    have d := Nat.mod_add_div (t%p+p*b-b) p
    unfold anchor
    omega
  simpa using congrArg (fun n : Nat => n % p) step

/-- The last six dates in the first window and all p+6 in the second. -/
def tested (H p t : Nat) : Prop := (H ≤ t+2 ∧ t ≤ H+3) ∨ band (2*H) p t

theorem reference_failure (H p : Nat) (hp : 0 < p) (room : p+2 ≤ H)
    (u v : Nat) (hu : both H p u) (hv : both H p v) (eq : u%p=v%p)
    (ne : residual u ≠ residual v) :
    ∃ t, tested H p t ∧ residual (anchor (H-p-2) p t) ≠ residual t := by
  let b := H-p-2
  have hb : b+p+2=H := by unfold b; omega
  apply Classical.byContradiction
  intro no
  have ok (t : Nat) (hit : both H p t) : residual (anchor b p t) = residual t := by
    by_cases selected : tested H p t
    · exact Classical.byContradiction (fun h => no ⟨t,selected,h⟩)
    have bd := anchor_phase b p t hp
    have ord : b ≤ t ∧ t < b+p := by
      unfold tested band at selected
      unfold both band at hit
      omega
    have same : anchor b p t = t := by
      let r := anchor b p t
      have e : r%p = t%p := bd.2.2
      have h1 := Nat.mod_add_div t p
      have h2 := Nat.mod_add_div r p
      rcases Nat.lt_trichotomy (r/p) (t/p) with l|m|g
      · have q := Nat.mul_le_mul_left p l
        rw [Nat.mul_succ] at q
        unfold r at *
        omega
      · rw [m] at h2
        unfold r at *
        omega
      · have q := Nat.mul_le_mul_left p g
        rw [Nat.mul_succ] at q
        unfold r at *
        omega
    rw [same]
  have same : anchor b p u = anchor b p v := by unfold anchor; rw [eq]
  exact ne ((ok u hu).symm.trans ((congrArg residual same).trans (ok v hv)))

theorem early_at_point {H p t k q : Nat}
    (dim : H=2^(k+1)) (hit : both H p t)
    (pos : 0 < q) (room : 4*q+p+2 ≤ 2^k) : Clean (4*q) t := by
  have d := Nat.pow_succ 2 k
  have e := Nat.pow_succ 2 (k+1)
  unfold both band at hit
  rcases hit with h | h
  · exact ⟨by omega,late_only q k t pos (by omega) (by omega)⟩
  · exact ⟨by omega,late_only q (k+1) t pos (by omega) (by omega)⟩

/-- Under the finite clock hypothesis some predetermined comparison fails.
    The same failed comparison works for all four-tick cuts in range. -/
theorem fixed_list (T p k H : Nat) (hp : 0 < p) (dim : H=2^(k+1))
    (room : T + 2^k + p + 2 ≤ H) (big : 8 ≤ H)
    (w : Bits) (pw : Per p w)
    (hw : ∀ t, T ≤ t → t ≤ 2*H+4 → w t = center t) :
    ∃ t, let a := anchor (H-p-2) p t
         tested H p t ∧ H ≤ a+p+2 ∧ a+2 < H ∧ a%p=t%p ∧
         residual a ≠ residual t ∧
         ∀ q : Nat, 0 < q → 4*q+p+2 ≤ 2^k →
           early (4*q) a 1 = false ∧ early (4*q) t 1 = false ∧
           late (4*q) (a-4*q) 1 ≠ late (4*q) (t-4*q) 1 := by
  obtain ⟨u,v,hu,hv,eq,ne⟩ := two_windows T p k H hp dim room big w pw hw
  obtain ⟨t,ts,bad⟩ := reference_failure H p hp (by omega) u v hu hv eq ne
  obtain ⟨lo,hi,he⟩ := anchor_phase (H-p-2) p t hp
  refine ⟨t,ts,by omega,by omega,he,bad,?_⟩
  intro q pos sq
  have a : both H p (anchor (H-p-2) p t) := .inl ⟨by omega,by omega⟩
  have b : both H p t := by unfold both band; unfold tested band at ts; omega
  have x := early_at_point dim a pos sq
  have y := early_at_point dim b pos sq
  refine ⟨(clean_iff _ _ x.1).mp x,(clean_iff _ _ y.1).mp y,?_⟩
  rw [← x.2,← y.2]
  exact bad

/-- Removing the known next-center and linear terms leaves exactly the OR gate. -/
def decoded (t : Nat) := xor (residual t) (xor (center (t+1)) (Edge.lin t 1))

theorem point_gate (t : Nat) : decoded t = gate t := by
  unfold decoded residual
  rw [gate_eq]
  exact (show ∀ a b c : Bool, xor (xor a b) (xor c b) = xor c a by decide) _ _ _

/-- All four center transitions, without assuming periodicity. -/
theorem value_rules (t : Nat) :
    residual t = xor (Edge.lin t 1)
      (if center t then !(center (t+1)) else xor (center (t+1)) (cell t 1)) := by
  have h := point_gate t
  unfold decoded gate at h
  exact (show ∀ a b c d e : Bool, xor a (xor c d) = (b || e) →
    a = xor d (if b then !c else xor c e) by decide) _ _ _ _ _ h

theorem no_white_drop (t : Nat) (a : center t = false) (b : center (t+1) = false)
    (s : decoded t = true) : decoded (t+1) = true := by
  rw [point_gate] at s ⊢
  exact gate_valid.2 t a b s

end Align
end

/-! ## Handoff -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Edge Align
namespace Handoff
set_option autoImplicit false

/-- Only the four equations at -2, -1, 0 and 1 are used for the translation. -/
def Band (f : Nat → Int → Bool) : Prop :=
  ∀ t x, -2 ≤ x → x ≤ 1 →
    f (t+1) x = rule (f t (x-1)) (f t x) (f t (x+1))

theorem actual : Band cell := by
  intro t x _ _
  rfl

variable {f : Nat → Int → Bool}

theorem back (hf : Band f) (s : Nat) (x : Int) (lo : -2 ≤ x) (hi : x ≤ 1) :
    f s (x-1) = xor (f (s+1) x) (f s x || f s (x+1)) := by
  rw [hf s x lo hi]
  exact (show ∀ a b c : Bool, a = xor (rule a b c) (b || c) by decide) _ _ _

theorem w1 (hf : Band f) (t : Nat) :
    f t (-1) = xor (f (t+1) 0) (f t 0 || f t 1) :=
  back hf t 0 (by decide) (by decide)

theorem w2 (hf : Band f) (t : Nat) :
    f t (-2) = xor (f (t+1) (-1)) (f t (-1) || f t 0) :=
  by simpa only [show (-1:Int)-1 = -2 by decide, show (-1:Int)+1 = 0 by decide] using back hf t (-1) (by decide) (by decide)

theorem w3 (hf : Band f) (t : Nat) :
    f t (-3) = xor (f (t+1) (-2)) (f t (-2) || f t (-1)) :=
  by simpa only [show (-2:Int)-1 = -3 by decide, show (-2:Int)+1 = -1 by decide] using back hf t (-2) (by decide) (by decide)

theorem second (hf : Band f) (s : Nat) (h : f (s+1) 0 = false) :
    f s (-2) = xor (xor (f (s+2) 0) (f (s+1) 1)) (f s 0 || f s 1) := by
  rw [w2 hf s, w1 hf (s+1), w1 hf s, h]
  exact (show ∀ n e b d : Bool, xor (xor n (false || e)) (xor false (b || d) || b)
    = xor (xor n e) (b || d) by decide) _ _ _ _

def mask (a b d : Bool) : Bool := if b then a else a && !d

private theorem triangle : ∀ a b u d e n : Bool, (a = false → u = true → d = true) →
    xor (xor (xor n e) (b || d))
      (xor (xor false (b || d)) (xor b (a || u) || a) || xor b (a || u))
    = xor (xor n e) (mask a b d) := by decide

theorem third (hf : Band f) (s : Nat) (h : f (s+2) 0 = false) :
    f s (-3) = xor (xor (f (s+3) 0) (f (s+2) 1)) (mask (f s 0) (f (s+1) 0) (f (s+1) 1)) := by
  rw [w3 hf s, second hf (s+1) h, w2 hf s, w1 hf (s+1), w1 hf s, h]
  apply triangle
  intro a u
  have eq : f (s+1) 1 = rule (f s 0) (f s 1) (f s 2) := hf s 1 (by decide) (by decide)
  rw [eq, a, u]
  rfl

/-- At the second white tick W3 is exactly the complement of W2. -/
theorem tied (hf : Band f) (s : Nat) (a : f s 0 = true)
    (b : f (s+1) 0 = false) (h : f (s+2) 0 = false) :
    f s (-3) = !(f (s+1) (-2)) := by
  rw [third hf s h, second hf (s+1) h, a, b]
  exact (show ∀ z d : Bool, xor z (mask true false d) = !(xor z (false || d)) by decide) _ _

/-- s is three ticks before the white date. -/
def tag (g : Nat → Int → Bool) (s : Nat) : Bool :=
  xor (g (s+1) (-3)) (g (s+1) 0 && !(g (s+2) 0) && g s (-3))

def tint (g : Nat → Int → Bool) (s : Nat) : Bool :=
  xor (g (s+4) 0) (mask (g (s+1) 0) (g (s+2) 0) (g s 0))

private theorem combine : ∀ a b c d u v n e : Bool,
    (b = false → v = xor (xor false d) (mask c a u)) →
    xor (xor (xor n e) (mask a b d)) (a && !b && v) = xor e (xor n (mask a b c)) := by
  decide

theorem translate (hf : Band f) (s : Nat) (h : f (s+3) 0 = false) :
    tag f s = xor (f (s+3) 1) (tint f s) := by
  unfold tag tint
  rw [third hf (s+1) h]
  apply combine _ _ _ _ (f (s+1) 1)
  intro b
  have eq := third hf s b
  rw [h] at eq
  exact eq

theorem lag_iff (hf : Band f) (s t : Nat) (hs : f (s+3) 0 = false)
    (ht : f (t+3) 0 = false) (a : f s 0 = f t 0)
    (b : f (s+1) 0 = f (t+1) 0) (c : f (s+2) 0 = f (t+2) 0)
    (n : f (s+4) 0 = f (t+4) 0) :
    tag f s = tag f t ↔ f (s+3) 1 = f (t+3) 1 := by
  rw [translate hf s hs, translate hf t ht]
  unfold tint
  rw [a, b, c, n]
  exact (show ∀ x y z : Bool, xor x z = xor y z ↔ x = y by decide) _ _ _

/-- For one white phase, even the set of working multiples is unchanged. -/
theorem phase_iff (a p m : Nat) (clock : ∀ s, a ≤ s → cell (s+p) 0 = cell s 0)
    (white : cell (a+3) 0 = false) :
    (∃ k, ∀ i, k ≤ i → tag cell (a+(i+m)*p) = tag cell (a+i*p)) ↔
    (∃ k, ∀ i, k ≤ i → cell (a+(i+m)*p+3) 1 = cell (a+i*p+3) 1) := by
  have step : ∀ i j, cell (a+i*p+j) 0 = cell (a+j) 0 := by
    intro i j
    induction i with
    | zero => rw [Nat.zero_mul, Nat.add_zero]
    | succ i ih =>
      rw [Nat.succ_mul, show a+(i*p+p)+j = a+i*p+j+p by omega, clock _ (by omega), ih]
  have each (i : Nat) := lag_iff actual (a+(i+m)*p) (a+i*p)
    ((step (i+m) 3).trans white) ((step i 3).trans white)
    ((step (i+m) 0).trans (step i 0).symm) ((step (i+m) 1).trans (step i 1).symm)
    ((step (i+m) 2).trans (step i 2).symm) ((step (i+m) 4).trans (step i 4).symm)
  exact ⟨fun ⟨k,h⟩ => ⟨k,fun i hi => (each i).mp (h i hi)⟩,
         fun ⟨k,h⟩ => ⟨k,fun i hi => (each i).mpr (h i hi)⟩⟩

/-- Every prescribed center and east trace extends left through any number of runs.
    The recurrence leaves the time-zero western values uncontrolled. -/
def west (c e : Nat → Bool) : Nat → Nat → Bool
  | 0, t => c t
  | 1, t => xor (c (t+1)) (c t || e t)
  | i+2, t => xor (west c e (i+1) (t+1)) (west c e (i+1) t || west c e i t)

theorem moves (c e : Nat → Bool) (i t : Nat) :
    west c e i (t+1) = rule (west c e (i+1) t) (west c e i t)
      (if i = 0 then e t else west c e (i-1) t) := by
  have cancel : ∀ x y z : Bool, x = rule (xor x (y || z)) y z := by decide
  cases i with
  | zero => simp only [west, ite_true]; exact cancel _ _ _
  | succ i =>
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
    conv => rhs; arg 1; rw [west]
    exact cancel _ _ _

theorem matched (i t : Nat) :
    west (fun s => cell s 0) (fun s => cell s 1) i t = cell t (-(i:Int)) := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    match i with
    | 0 => rfl
    | 1 => exact (w1 actual t).symm
    | i+2 =>
      rw [west, ih (i+1) (by omega), ih (i+1) (by omega), ih i (by omega)]
      have r := cell_left t (-((i+1:Nat):Int))
      rw [show -(((i+1:Nat):Int))-1 = -(((i+2:Nat):Int)) by omega,
          show -(((i+1:Nat):Int))+1 = -(i:Int) by omega] at r
      exact r.symm

theorem initial (i : Nat) (hp : 0 < i) :
    west (fun s => cell s 0) (fun s => cell s 1) i 0 = false := by
  rw [matched]
  change decide (-(i:Int) = (0:Int)) = false
  simp [show -(i:Int) ≠ 0 by omega]

/-- A single intervening black. The first new eastern reading sees three old eastern cells. -/
theorem one_black (t : Nat) (h : cell t 0 = false) (b : cell (t+1) 0 = true) :
    cell (t+2) 1 = !(cell t 1 || cell t 2 || cell t 3) := by
  change rule (cell (t+1) 0) (rule (cell t 0) (cell t 1) (cell t 2))
    (rule (cell t 1) (cell t 2) (cell t 3)) = _
  rw [h,b]
  exact (show ∀ a d e : Bool, rule true (rule false a d) (rule a d e) =
    !(a || d || e) by decide) _ _ _

/-- With a 0101 center, an east-ended white forces the next white to end by the west. -/
theorem alternate (t : Nat) (a : cell t 0 = false) (b : cell (t+1) 0 = true)
    (c : cell (t+2) 0 = false) (d : cell (t+3) 0 = true) (e : cell t 1 = true) :
    cell (t+2) 1 = false ∧ cell (t+2) (-1) = true := by
  have z := one_black t a b
  rw [e] at z
  have z' : cell (t+2) 1 = false := z
  refine ⟨z', ?_⟩
  rw [w1 actual, d, c, z']
  rfl

/-- With a 0110 center after an east finish, the fourth eastern cell can decide the handoff. -/
theorem two_black (t : Nat) (h : cell t 0 = false) (b : cell (t+1) 0 = true)
    (c : cell (t+2) 0 = true) (e : cell t 1 = true) :
    cell (t+3) 1 = (!(cell t 2) || !(cell t 3 || cell t 4)) := by
  change rule (cell (t+2) 0)
    (rule (cell (t+1) 0) (rule (cell t 0) (cell t 1) (cell t 2))
      (rule (cell t 1) (cell t 2) (cell t 3)))
    (rule (rule (cell t 0) (cell t 1) (cell t 2)) (rule (cell t 1) (cell t 2) (cell t 3))
      (rule (cell t 2) (cell t 3) (cell t 4))) = _
  rw [h,b,c,e]
  exact (show ∀ x y z : Bool,
    rule true (rule true (rule false true x) (rule true x y))
      (rule (rule false true x) (rule true x y) (rule x y z)) =
    (!x || !(y || z)) by decide) _ _ _

/-- Incoming correction from site -3 and the two new nonlinear sources. -/
def packet (t : Nat) : Bool :=
  xor (xor (row t 3) (lin t 3)) (xor (source t 1) (source (t+1) 0))

theorem two_step (t : Nat) :
    residual (t+2) = xor (residual t) (packet t) := by
  unfold residual packet source
  rw [row_step (t+1) 0, row_step t 1, lin_step (t+1) 0, lin_step t 1]
  have same : lin (t+1) 0 = row (t+1) 0 := rfl
  rw [same]
  exact (show ∀ a b c d e f g : Bool,
    xor (rule (rule a b c) d e) (xor (xor f g) e) =
    xor (xor c g) (xor (xor a f) (xor (b && !c) (d && !e))) by decide)
    (row t 3) (row t 2) (row t 1) (row (t+1) 1) (row (t+1) 0) (lin t 3) (lin t 1)

def chain (t : Nat) : Nat → Bool
  | 0 => false
  | k+1 => xor (chain t k) (packet (t+2*k))

theorem transport (t k : Nat) :
    residual (t+2*k) = xor (residual t) (chain t k) := by
  induction k with
  | zero => simp [chain]
  | succ k ih =>
    rw [show t+2*(k+1) = t+2*k+2 by omega, two_step, ih, chain]
    exact (show ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) by decide) _ _ _

theorem from_dot (b k : Nat) (small : b ≤ 1) : residual (b+2*k) = chain b k := by
  have init : residual b = false := by
    match b with
    | 0 => rfl
    | 1 => rfl
    | n+2 => omega
  rw [transport, init]
  exact (show ∀ a : Bool, xor false a = a by decide) _

/-- A white-phase match over an even lag tests every incoming packet, with cancellations. -/
theorem packet_iff (t k : Nat) (h : cell t 0 = false)
    (h' : cell (t+2*k) 0 = false) (n : cell (t+2*k+1) 0 = cell (t+1) 0) :
    cell (t+2*k) 1 = cell t 1 ↔ chain t k = xor (lin t 1) (lin (t+2*k) 1) := by
  have z := transport t k
  unfold residual at z
  change xor (cell (t+2*k) (-1)) _ = xor (xor (cell t (-1)) _) _ at z
  rw [w1 actual (t+2*k), w1 actual t, h, h', n] at z
  exact (show ∀ v a b c d x : Bool,
    xor (xor v (false || a)) d = xor (xor (xor v (false || b)) c) x →
      (a=b ↔ x = xor c d) by decide) _ _ _ _ _ _ z

/-- If east ended a white, two intervening blacks ensure that east is high
    by the second new white, irrespective of the incoming fourth cell. -/
theorem second_white (t : Nat) (a : cell t 0 = false) (b : cell (t+1) 0 = true)
    (c : cell (t+2) 0 = true) (d : cell (t+3) 0 = false) (e : cell t 1 = true) :
    cell (t+4) 1 = true := by
  have z := one_black t a b
  rw [e] at z
  have z' : cell (t+2) 1 = false := z
  change rule (cell (t+3) 0) (rule (cell (t+2) 0) (cell (t+2) 1) (cell (t+2) 2))
    (rule (cell (t+2) 1) (cell (t+2) 2) (cell (t+2) 3)) = true
  rw [d,c,z']
  exact (show ∀ u v : Bool, rule false (rule true false u) (rule false u v) = true by decide) _ _

theorem stays (t m : Nat) (h : ∀ i, i < m → cell (t+i) 0 = false)
    (e : cell t 1 = true) : cell (t+m) 1 = true := by
  induction m with
  | zero => exact e
  | succ m ih =>
    change rule (cell (t+m) 0) (cell (t+m) 1) (cell (t+m) 2) = true
    rw [h m (by omega), ih (fun i hi => h i (by omega))]
    rfl

/-- Exactly two black ticks between the runs and any next white length m+2. -/
theorem east_again (t m : Nat) (a : cell t 0 = false) (b : cell (t+1) 0 = true)
    (c : cell (t+2) 0 = true) (e : cell t 1 = true)
    (white : ∀ i, i ≤ m+1 → cell (t+3+i) 0 = false) (finish : cell (t+4+m+1) 0 = true) :
    cell (t+4+m) 1 = true ∧ cell (t+4+m) (-1) = false := by
  have strip (i : Nat) (hi : i ≤ m) : cell (t+4+i) 0 = false := by
    rw [show t+4+i = t+3+(i+1) by omega]
    exact white _ (by omega)
  have h := stays (t+4) m (fun i hi => strip i (by omega))
    (second_white t a b c (white 0 (by omega)) e)
  refine ⟨h,?_⟩
  rw [w1 actual, strip m (by omega), finish, h]
  rfl

/-- If east is zero under a black center, its reading two ticks later is
    exactly the complement of the intervening center, for every eastern row. -/
theorem stride (s : Nat) (c : cell s 0 = true) (z : cell s 1 = false) :
    cell (s+2) 1 = !(cell (s+1) 0) := by
  change rule (cell (s+1) 0) (rule (cell s 0) (cell s 1) (cell s 2))
    (rule (cell s 1) (cell s 2) (cell s 3)) = _
  rw [c,z]
  exact (show ∀ b x y : Bool,
    rule b (rule true false x) (rule false x y) = !b by decide) _ _ _

theorem stride_chain (s k : Nat) (z : cell s 1 = false)
    (black : ∀ i, i < 2*k → cell (s+i) 0 = true) :
    cell (s+2*k) 1 = false := by
  induction k with
  | zero => exact z
  | succ k ih =>
    have h := ih (fun i hi => black i (by omega))
    rw [show s+2*(k+1) = s+2*k+2 by omega, stride _ (black _ (by omega)) h,
        Nat.add_assoc s (2*k) 1, black _ (by omega)]
    rfl

/-- Start a zero at t+2 or t+3. The latter needs a second black tick. -/
def delay (t : Nat) : Nat := if cell t 1 || cell t 2 || cell t 3 then 0 else 1

theorem seed (t : Nat) (a : cell t 0 = false) (b : cell (t+1) 0 = true)
    (extra : delay t = 1 → cell (t+2) 0 = true) :
    cell (t+2+delay t) 1 = false := by
  have h := one_black t a b
  unfold delay at *
  cases bits : cell t 1 || cell t 2 || cell t 3 with
  | true =>
    rw [bits] at h
    exact h
  | false =>
    rw [bits] at h extra
    change rule (cell (t+2) 0) (cell (t+2) 1) (cell (t+2) 2) = false
    rw [extra rfl,h]
    rfl

/-- Black gap 1 + delay + 2k, followed by one white. -/
theorem west_finish (t k : Nat) (a : cell t 0 = false)
    (black : ∀ i, i < 1 + delay t + 2*k → cell (t+1+i) 0 = true)
    (white : cell (t+2+delay t+2*k) 0 = false)
    (finish : cell (t+2+delay t+2*k+1) 0 = true) :
    cell (t+2+delay t+2*k) 1 = false ∧ cell (t+2+delay t+2*k) (-1) = true := by
  have h := seed t a (black 0 (by omega)) (fun h => black 1 (by omega))
  have z := stride_chain _ k h (by
    intro i hi
    rw [show t+2+delay t+i = t+1+(1+delay t+i) by omega]
    exact black _ (by omega))
  refine ⟨z,?_⟩
  rw [w1 actual, white, finish, z]
  rfl

theorem high_finish (s m : Nat) (z : cell s 1 = true)
    (white : ∀ i, i ≤ m → cell (s+i) 0 = false)
    (finish : cell (s+m+1) 0 = true) :
    cell (s+m) 1 = true ∧ cell (s+m) (-1) = false := by
  have h := stays s m (fun i hi => white i (by omega)) z
  refine ⟨h,?_⟩
  rw [w1 actual, white m (by omega), finish, h]
  rfl

/-- Black gap 2 + delay + 2k, followed by m+2 whites. -/
theorem east_finish (t k m : Nat) (a : cell t 0 = false)
    (black : ∀ i, i < 2 + delay t + 2*k → cell (t+1+i) 0 = true)
    (first : cell (t+2+delay t+2*k+1) 0 = false)
    (white : ∀ i, i ≤ m → cell (t+2+delay t+2*k+2+i) 0 = false)
    (finish : cell (t+2+delay t+2*k+2+m+1) 0 = true) :
    cell (t+2+delay t+2*k+2+m) 1 = true ∧ cell (t+2+delay t+2*k+2+m) (-1) = false := by
  have h := seed t a (black 0 (by omega)) (fun h => black 1 (by omega))
  have z := stride_chain _ k h (by
    intro i hi
    rw [show t+2+delay t+i = t+1+(1+delay t+i) by omega]
    exact black _ (by omega))
  have last : cell (t+2+delay t+2*k) 0 = true := by
    rw [show t+2+delay t+2*k = t+1+(1+delay t+2*k) by omega]
    exact black _ (by omega)
  apply high_finish _ _ _ white finish
  rw [stride _ last z, first]
  rfl

/-- Exceptional gap of one with a white triple, for all lengths of the next white run. -/
theorem instant (t m : Nat) (a : cell t 0 = false) (b : cell (t+1) 0 = true)
    (empty : (cell t 1 || cell t 2 || cell t 3) = false)
    (white : ∀ i, i ≤ m → cell (t+2+i) 0 = false)
    (finish : cell (t+2+m+1) 0 = true) :
    cell (t+2+m) 1 = true ∧ cell (t+2+m) (-1) = false := by
  apply high_finish _ _ _ white finish
  rw [one_black t a b, empty]
  rfl

/-- After west ends the old white, +2 and +3 alone select the next
    finisher in a 0101 center block. -/
theorem after_west (t : Nat) (a : cell t 0 = false) (b : cell (t+1) 0 = true)
    (c : cell (t+2) 0 = false) (d : cell (t+3) 0 = true) (e : cell t 1 = false) :
    cell (t+2) 1 = !(cell t 2 || cell t 3) ∧
    cell (t+2) (-1) = (cell t 2 || cell t 3) := by
  have h : cell (t+2) 1 = !(cell t 2 || cell t 3) := by
    rw [one_black t a b, e]
    rfl
  refine ⟨h,?_⟩
  rw [w1 actual (t+2), d, c, h]
  cases cell t 2 <;> cases cell t 3 <;> rfl

theorem contributions : ∀ l c r : Bool,
    rule l c r = xor (xor l r) (c && !r) ∧
    rule l c r = xor (xor (xor l c) r) (c && r) := by decide

/-- Black center, white east neighbor, +2 white, +3 white.
    The Rule 90 stride already fails on these inputs. Rule 150 fails when +3 is black. -/
theorem stride_control (b : Bool) :
    rule b (rule true false false) (rule false false false) = !b ∧
    xor b (xor false false) = b ∧
    xor (xor b (xor (xor true false) false)) (xor (xor false false) false) = !b ∧
    xor (xor b (xor (xor true false) false)) (xor (xor false false) true) = b := by
  cases b <;> decide

theorem packet_examples : packet 1 = true ∧ packet 6 = false ∧
    xor (row 6 3) (lin 6 3) = false ∧ source 6 1 = true ∧ source 7 0 = true := by
  decide

/-- If the two-tick addition were always odd, R itself would repeat every four ticks. -/
theorem odd_gives_four (t : Nat) (h : packet t = true) (k : packet (t+2) = true) :
    residual (t+4) = residual t := by
  rw [two_step (t+2),two_step t,h,k]
  exact (show ∀ x : Bool, xor (xor x true) true = x by decide) _

/-- The incoming bit is measured at -3, before the two fresh additions. -/
def inbound (s : Nat) : Bool := xor (row s 3) (lin s 3)

/-- Required incoming bit for a proposed next center b. All readings precede the tested output. -/
def need (s : Nat) (b : Bool) : Bool :=
  xor (xor b (cell (s+2) 0 || cell (s+2) 1))
    (xor (lin (s+2) 1) (xor (residual s) (xor (source s 1) (source (s+1) 0))))

theorem inbound_iff (s : Nat) (b : Bool) :
    inbound s = need s b ↔ cell (s+3) 0 = b := by
  have eq := two_step s
  change xor (cell (s+2) (-1)) (lin (s+2) 1) =
    xor (residual s) (xor (inbound s) (xor (source s 1) (source (s+1) 0))) at eq
  rw [w1 actual (s+2)] at eq
  unfold need
  exact (show ∀ a g l r u x z : Bool, xor (xor a g) l = xor r (xor u x) →
    (u = xor (xor z g) (xor l (xor r x)) ↔ a=z) by decide)
    (cell (s+3) 0) (cell (s+2) 0 || cell (s+2) 1) (lin (s+2) 1)
    (residual s) (inbound s) (xor (source s 1) (source (s+1) 0)) b eq

end Handoff
end
