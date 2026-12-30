import Ruliology.CellularAutomata.Rule30Prize

/-! # Five-cell seeds and propagation from the two sides -/

/-! ## Seeds -/
section
open Ruliology.CellularAutomata Rule30Jen
namespace SeedRead
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Five initial sites from -2 on the left to +2 on the right. -/
def row (w : Nat) (i : Int) : Bool :=
  if -2 ≤ i ∧ i ≤ 2 then w.testBit (2-i).toNat else false

def step (x : Int → Bool) (i : Int) := rule (x (i-1)) (x i) (x (i+1))

def run (w : Nat) : Nat → Int → Bool
  | 0 => row w
  | t+1 => step (run w t)

/-- Spatial form of the public append law in Rule30LiftedShortSeeds.orbit_A. -/
def Linked (x y : Int → Bool) (k : Int) : Prop :=
  x k = true ∧ (∀ i, k < i → x i = false) ∧
  y k = (!x (k-1)) ∧ y (k+1) = true ∧ (∀ i, k+1 < i → y i = false) ∧
  ∀ i, i < k → x i = y i

theorem move {x y : Int → Bool} {k : Int} (h : Linked x y k) :
    Linked (step x) (step y) (k+1) := by
  obtain ⟨xk,xz,yk,y1,yz,eq⟩ := h
  have shield : step x k = step y k := by
    simp only [step,rule,xk,y1,eq (k-1) (by omega),Bool.true_or,Bool.or_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [step,rule,show k+1-1=k by omega,xk,xz _ (show k<k+1 by omega),
      xz _ (show k<k+1+1 by omega)]
  · intro i hi
    simp [step,rule,xz _ (show k<i-1 by omega),xz _ (show k<i by omega),xz _ (show k<i+1 by omega)]
  · simp only [step,rule,show k+1-1=k by omega,y1,yk,xk]
    cases x (k-1) <;> rfl
  · simp [step,rule,show k+1+1-1=k+1 by omega,y1,yz _ (show k+1<k+1+1 by omega),
      yz _ (show k+1<k+1+1+1 by omega)]
  · intro i hi
    simp [step,rule,yz _ (show k+1<i-1 by omega),yz _ (show k+1<i by omega),
      yz _ (show k+1<i+1 by omega)]
  · intro i hi
    by_cases e : i=k
    · exact e.symm ▸ shield
    by_cases near : i+1=k
    · have pin : y k = (!x i) := by rwa [show k-1=i by omega] at yk
      simp only [step,near, xk, pin, ← eq _ (show i-1<k by omega), ← eq _ (show i<k by omega)]
      cases x i <;> rfl
    simp only [step,eq _ (show i-1<k by omega),eq _ (show i<k by omega),
      eq _ (show i+1<k by omega)]

theorem follows {x y : Nat} {k : Int} (h : Linked (row x) (row y) k) (t : Nat) :
    Linked (run x t) (run y t) (k+t) := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [show k+↑(t+1)=k+↑t+1 by omega]
    exact move ih

def localTest (a b : Nat) (k i : Int) : Bool :=
  if i < k then row a i == row b i else
  if i = k then row a i && (row b i == (!row a (k-1))) else
  (!row a i) && (row b i == decide (i=k+1))

theorem checked {a b : Nat} {k : Int} (lo : -2 ≤ k) (hi : k ≤ 1)
    (check : ∀ j : Fin 5, localTest a b k ((j.val:Int)-2) = true) :
    Linked (row a) (row b) k := by
  have all (i : Int) : localTest a b k i = true := by
    by_cases v : -2 ≤ i ∧ i ≤ 2
    · have h := check ⟨(i+2).toNat,by omega⟩
      change localTest a b k (↑(i+2).toNat - 2) = true at h
      rwa [show (↑(i+2).toNat:Int)-2=i by omega] at h
    · have ne : i ≠ k+1 := by omega
      simp [localTest,row,v,ne,show i ≠ k by omega]
  have on := all k
  simp [localTest] at on
  have right (i : Int) (h : k < i) :
      row a i = false ∧ row b i = decide (i=k+1) := by
    simpa [localTest,show ¬ i<k by omega,show i ≠ k by omega] using all i
  refine ⟨on.1,fun i hi => (right i hi).1,on.2,?_,?_,?_⟩
  · simpa using (right (k+1) (by omega)).2
  · intro i h
    simpa [show i ≠ k+1 by omega] using (right i (by omega)).2
  · intro i h
    simpa [localTest,h] using all i

theorem center_append {a b : Nat} {k : Int} (lo : -2 ≤ k) (hi : k ≤ 1)
    (check : ∀ j : Fin 5, localTest a b k ((j.val:Int)-2) = true)
    (t : Nat) (ht : 3 ≤ t) : run b t 0 = run a t 0 :=
  ((follows (checked lo hi check) t).2.2.2.2.2 0 (by omega)).symm

theorem advance {a b : Nat}
    (check : ∀ j : Fin 7, step (row a) ((j.val:Int)-3) = row b ((j.val:Int)-3)) (t : Nat) :
    run b t = run a (t+1) := by
  induction t with
  | zero =>
    funext i
    change row b i = step (row a) i
    by_cases v : -3 ≤ i ∧ i ≤ 3
    · have h := check ⟨(i+3).toNat,by omega⟩
      change step (row a) (↑(i+3).toNat - 3) = row b (↑(i+3).toNat - 3) at h
      rw [show (↑(i+3).toNat:Int)-3=i by omega] at h
      exact h.symm
    · simp [step,rule,row, show ¬(-2≤i ∧ i≤2) by omega,
        show ¬(-2≤i-1 ∧ i-1≤2) by omega, show ¬(-2≤i+1 ∧ i+1≤2) by omega]
  | succ n ih => exact congrArg step ih

theorem singleton (t : Nat) : run 4 t = cell t := by
  induction t with
  | zero =>
    funext i
    by_cases v : -2 ≤ i ∧ i ≤ 2
    · have h : ∀ j : Fin 5, row 4 ((j.val:Int)-2) = cell 0 ((j.val:Int)-2) := by decide
      have z := h ⟨(i+2).toNat,by omega⟩
      change row 4 (↑(i+2).toNat-2) = cell 0 (↑(i+2).toNat-2) at z
      rwa [show (↑(i+2).toNat:Int)-2=i by omega] at z
    · simp [run,row,cell,v,show i ≠ 0 by omega]
  | succ t ih => exact congrArg step ih

/-- All nontrivial links between the 32 fixed initial pictures. -/
theorem links (t : Nat) (h : 3 ≤ t) :
    run 3 t 0 = run 2 t 0 ∧
    run 5 t 0 = run 6 t 0 ∧
    run 6 t 0 = run 4 t 0 ∧
    run 7 t 0 = run 2 (t+1) 0 ∧
    run 10 t 0 = run 12 t 0 ∧
    run 11 t 0 = run 10 t 0 ∧
    run 12 t 0 = run 8 t 0 ∧
    run 13 t 0 = run 14 t 0 ∧
    run 14 t 0 = run 4 (t+1) 0 ∧
    run 19 t 0 = run 18 t 0 ∧
    run 20 t 0 = run 24 t 0 ∧
    run 21 t 0 = run 22 t 0 ∧
    run 22 t 0 = run 20 t 0 ∧
    run 24 t 0 = run 16 t 0 ∧
    run 25 t 0 = run 14 (t+1) 0 ∧
    run 26 t 0 = run 28 t 0 ∧
    run 27 t 0 = run 26 t 0 ∧
    run 28 t 0 = run 8 (t+1) 0 ∧
    run 29 t 0 = run 30 t 0 := by
  exact ⟨center_append (a:=2) (b:=3) (k:=(1)) (by decide) (by decide) (by decide) t h,
    center_append (a:=6) (b:=5) (k:=(1)) (by decide) (by decide) (by decide) t h,
    center_append (a:=4) (b:=6) (k:=(0)) (by decide) (by decide) (by decide) t h,
    congrFun (advance (a:=2) (b:=7) (by decide) t) 0,
    center_append (a:=12) (b:=10) (k:=(0)) (by decide) (by decide) (by decide) t h,
    center_append (a:=10) (b:=11) (k:=(1)) (by decide) (by decide) (by decide) t h,
    center_append (a:=8) (b:=12) (k:=(-1)) (by decide) (by decide) (by decide) t h,
    center_append (a:=14) (b:=13) (k:=(1)) (by decide) (by decide) (by decide) t h,
    congrFun (advance (a:=4) (b:=14) (by decide) t) 0,
    center_append (a:=18) (b:=19) (k:=(1)) (by decide) (by decide) (by decide) t h,
    center_append (a:=24) (b:=20) (k:=(-1)) (by decide) (by decide) (by decide) t h,
    center_append (a:=22) (b:=21) (k:=(1)) (by decide) (by decide) (by decide) t h,
    center_append (a:=20) (b:=22) (k:=(0)) (by decide) (by decide) (by decide) t h,
    center_append (a:=16) (b:=24) (k:=(-2)) (by decide) (by decide) (by decide) t h,
    congrFun (advance (a:=14) (b:=25) (by decide) t) 0,
    center_append (a:=28) (b:=26) (k:=(0)) (by decide) (by decide) (by decide) t h,
    center_append (a:=26) (b:=27) (k:=(1)) (by decide) (by decide) (by decide) t h,
    congrFun (advance (a:=8) (b:=28) (by decide) t) 0,
    center_append (a:=30) (b:=29) (k:=(1)) (by decide) (by decide) (by decide) t h⟩

theorem six (t : Nat) :
    run 4 t 0 = Rule30Prize.center t ∧ run 5 t 0 = Rule30Prize.center t ∧
    run 6 t 0 = Rule30Prize.center t ∧ run 13 t 0 = Rule30Prize.center (t+1) ∧
    run 14 t 0 = Rule30Prize.center (t+1) ∧ run 25 t 0 = Rule30Prize.center (t+2) := by
  by_cases ht : t < 3
  · have : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases this with e | e | e <;> subst t <;> decide
  have a := center_append (a:=4) (b:=6) (k:=0) (by decide) (by decide) (by decide) t (by omega)
  have b := center_append (a:=6) (b:=5) (k:=1) (by decide) (by decide) (by decide) t (by omega)
  have c := center_append (a:=14) (b:=13) (k:=1) (by decide) (by decide) (by decide) t (by omega)
  rw [b,a,c,advance (a:=14) (b:=25) (by decide),advance (a:=4) (b:=14) (by decide),
    advance (a:=4) (b:=14) (by decide),singleton,singleton,singleton]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def after2 (a b c d e : Bool) : Bool :=
  rule (rule a b c) (rule b c d) (rule c d e)

def after3 (l a b c d e r : Bool) : Bool :=
  rule (after2 l a b c d) (after2 a b c d e) (after2 b c d e r)

/-- The outside left bit always flips the result. The right bit has four openings. -/
theorem third : ∀ l a b c d e r : Bool,
    after3 l a b c d e r =
      xor (xor (after3 false a b c d e false) l)
        (r && (!e) && (d == c) && (a == (b && c))) := by decide

theorem real_third (t : Nat) : cell (t+3) 0 =
    after3 (cell t (-3)) (cell t (-2)) (cell t (-1)) (cell t 0)
      (cell t 1) (cell t 2) (cell t 3) := by rfl

end SeedRead
end
