import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30MaskedJen

/-! # Grouping discrepancies under a hypothetical period -/

/-! ## Separation -/
section
open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30MaskedJen
namespace DotMarks
set_option autoImplicit false
set_option maxHeartbeats 1100000

/-- Strictly eastern two-site observation at the earlier time. -/
def east (t : Nat) : Bool := cell t 1 || cell t 2

/-- Two western cells read using one fixed background bit. -/
def west (c : Bool) (t : Nat) : Bool :=
  xor (cell t (-2)) (cell t (-1) || c)

/-- If the next tick is white the two observations predict the second tick. -/
theorem pair {t : Nat} (white : center (t+1) = false) :
    center (t+2) = xor (west (center t) t) (xor (center t) (east t)) := by
  change xor (west (center t) t) (center (t+1) || xor (center t) (east t)) = _
  rw [white, Bool.false_or]

theorem launch {s t : Nat}
    (a : center s = center t) (b : center (s+1) = false)
    (c : center (t+1) = false) (d : center (s+2) = center (t+2))
    (e : east s ≠ east t) :
    west (center s) s ≠ west (center s) t ∧ cell (s+1) 1 ≠ cell (t+1) 1 := by
  rw [pair b, pair c, ← a] at d
  change _ ∧ xor (center s) (east s) ≠ xor (center t) (east t)
  rw [← a]
  exact (show ∀ i j k x y : Bool,
    xor i (xor k x) = xor j (xor k y) → x ≠ y →
    i ≠ j ∧ xor k x ≠ xor k y by decide) _ _ _ _ _ d e

/-- No tail assumption. A dot-specific left-edge bound from window_jen,
    with the second outcome observed one tick BEFORE the visible change. -/
theorem dot_test (a D : Nat) (pos : 0 < D) :
    (∃ t, a ≤ t ∧ t ≤ 2*a+D+2 ∧ center t ≠ center (t+D)) ∨
    ∃ s, a ≤ s ∧ s ≤ 2*a+D ∧
      center (s+1) = false ∧ center (s+D+1) = false ∧
      center s = center (s+D) ∧ east s ≠ east (s+D) ∧
      west (center s) s ≠ west (center s) (s+D) ∧
      cell (s+1) 1 ≠ cell (s+D+1) 1 := by
  classical
  by_cases bad : ∃ t, a ≤ t ∧ t ≤ 2*a+D+2 ∧ center t ≠ center (t+D)
  · exact .inl bad
  have h (t : Nat) (l : a ≤ t) (u : t ≤ 2*a+D+2) : center t = center (t+D) :=
    Classical.byContradiction fun z => bad ⟨t,l,u,z⟩
  right
  apply Classical.byContradiction
  intro no
  apply window_jen (t₁ := a+1) (t₂ := a+D+1) (by omega)
  · intro i hi
    change center _ = center _
    rw [show a+D+1+i=a+1+i+D by omega]
    exact h _ (by omega) (by omega)
  intro i hi
  let s := a+i
  have hs : s ≤ 2*a+D := by dsimp [s]; omega
  have lo : a ≤ s := by dsimp [s]; omega
  rw [show a+1+i=s+1 by dsimp [s]; omega, show a+D+1+i=s+D+1 by dsimp [s]; omega]
  have h0 := h s lo (by omega)
  have h1 := h (s+1) (by omega) (by omega)
  have h2 := h (s+2) (by omega) (by omega)
  rw [Nat.add_right_comm s 1 D] at h1
  rw [Nat.add_right_comm s 2 D] at h2
  change (center (s+1) || xor (center s) (east s)) =
    (center (s+D+1) || xor (center (s+D)) (east (s+D)))
  cases b : center (s+1) with
  | true => rw [← h1, b]; rfl
  | false =>
    have c := h1.symm.trans b
    have eq : east s = east (s+D) :=
      Classical.byContradiction fun e => no ⟨s,lo,hs,b,c,h0,e,launch h0 b c h2 e⟩
    rw [c,h0,eq]

/-- A directed change across D contains a same-direction change across
    every positive divisor. The selected start is on that divisor's grid. -/
theorem substep (u : Nat → Bool) (s q m : Nat) (z : Bool)
    (first : u s = z) (last : u (s+q*m) = !z) :
    ∃ j, j < m ∧ u (s+q*j) = z ∧ u (s+q*j+q) = !z := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, first] at last
    cases z <;> contradiction
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at last
    by_cases eq : u (s+q*m) = z
    · exact ⟨m, Nat.lt_succ_self _, eq, last⟩
    have alt : u (s+q*m) = !z :=
      (show ∀ x y : Bool, x ≠ y → x = !y by decide) _ _ eq
    obtain ⟨j,hj,b,e⟩ := ih alt
    exact ⟨j,by omega,b,e⟩

def Clock (T p : Nat) : Prop := ∀ t, T ≤ t → center (t+p) = center t

theorem many {T p : Nat} (per : Clock T p) {q : Nat} (mul : p ∣ q) (t : Nat) (l : T ≤ t) :
    center t = center (t+q) := by
  obtain ⟨m,rfl⟩ := mul
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ← ih]

/-- A single packet of width D, with a shared start and oriented endpoints.
    For every requested lag both observations differ on the SAME comparison.
    The two observations read disjoint sites once the driver bit is fixed. -/
def Packet (p r D a : Nat) (b : Bool) : Prop :=
  ∃ s, a ≤ s ∧ s ≤ 2*a+D ∧ s%p=r ∧ east s=b ∧ east (s+D)= !b ∧
    ∀ q, 0 < q → p ∣ q → q ∣ D →
    ∃ t, s ≤ t ∧ t+q ≤ s+D ∧ t%p=r ∧
      center t = center s ∧ center (t+q) = center s ∧
      center (t+1) = false ∧ center (t+q+1) = false ∧
      east t=b ∧ east (t+q)= !b ∧
      west (center s) t ≠ west (center s) (t+q) ∧
      cell (t+1) 1 ≠ cell (t+q+1) 1

theorem every_scale {T p : Nat} (per : Clock T p)
    (a D : Nat) (ha : T ≤ a) (pos : 0 < D) (mul : p ∣ D) :
    ∃ r, r < p ∧ ∃ b, Packet p r D a b := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos mul pos
  rcases dot_test a D pos with ⟨t,h,_,e⟩|⟨s,l,h,w,_,_,e,_⟩
  · exact (e (many per mul t (by omega))).elim
  have alt : east (s+D) = !east s :=
    (show ∀ x y : Bool, x ≠ y → y = !x by decide) _ _ e
  refine ⟨s%p, Nat.mod_lt s hp, east s,s,l,h,rfl,rfl,alt,?_⟩
  intro q _hq dq dd
  obtain ⟨m,hm⟩ := dd
  have endval : east (s+q*m) = !east s := by rw [← hm]; exact alt
  obtain ⟨j,hj,u,v⟩ := substep east s q m (east s) rfl endval
  have lt := Nat.mul_le_mul_left q hj
  rw [Nat.mul_succ] at lt
  let t := s+q*j
  have st : s ≤ t := Nat.le_add_right _ _
  have tt : t+q ≤ s+D := by dsimp [t]; omega
  have jd : p ∣ q*j := Nat.dvd_mul_right_of_dvd dq _
  have ph : t%p=s%p := by
    obtain ⟨k,hk⟩ := jd
    dsimp [t]
    rw [hk, Nat.add_mul_mod_self_left]
  have z := many per jd s (by omega)
  have z1 := many per jd (s+1) (by omega)
  rw [Nat.add_right_comm s 1 (q*j)] at z1
  have off : center (t+1) = false := z1.symm.trans w
  have eq := many per dq t (by omega)
  have eq1 := many per dq (t+1) (by omega)
  have eq2 := many per dq (t+2) (by omega)
  rw [Nat.add_right_comm t 1 q] at eq1
  rw [Nat.add_right_comm t 2 q] at eq2
  have off' := eq1.symm.trans off
  have ne : east t ≠ east (t+q) := by
    change east (s+q*j) ≠ east (s+q*j+q)
    rw [u,v]
    cases east s <;> decide
  have cert := launch eq off off' eq2 ne
  have zs : center t = center s := z.symm
  rw [zs] at cert
  exact ⟨t,st,tt,ph,zs,eq.symm.trans zs,off,off',u,v,cert⟩

/-- A finite common multiplier. No asymptotic assumption on the orbit. -/
def wheel : Nat → Nat
  | 0 => 1
  | n+1 => wheel n * (n+1)

theorem wheel_pos (n : Nat) : 0 < wheel n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos n)

theorem wheel_div (i n : Nat) (pos : 0 < i) (lim : i ≤ n) : i ∣ wheel n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [wheel]
    by_cases top : i = n+1
    · rw [top]; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

noncomputable def tally (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => tally P n + @ite Nat (P n) (Classical.propDecidable _) 1 0

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem full (P : Nat → Nat → Prop) (m : Nat) (cover : ∀ j, ∃ i, i<m ∧ P i j)
    (n : Nat) : n ≤ total (fun i => tally (P i) n) m := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    have inc (k : Nat) :
        total (fun i => tally (P i) (n+1)) k ≥ total (fun i => tally (P i) n) k ∧
        ((∃ i, i<k ∧ P i n) →
          total (fun i => tally (P i) (n+1)) k > total (fun i => tally (P i) n) k) := by
      induction k with
      | zero =>
        constructor
        · exact Nat.le_refl _
        · rintro ⟨i,lt,_⟩; omega
      | succ k step =>
        simp only [total, tally] at step ⊢
        have low := step.1
        constructor
        · omega
        · rintro ⟨i,lt,on⟩
          by_cases endp : i=k
          · subst i; rw [ite_eq_left on]; omega
          · have u := step.2 ⟨i,by omega,on⟩; omega
    have h := (inc m).2 (cover n)
    omega

theorem pigeon (P : Nat → Nat → Prop) (m : Nat) (pos : 0<m)
    (cover : ∀ j, ∃ i, i<m ∧ P i j) (n : Nat) :
    ∃ i, i<m ∧ n ≤ m * tally (P i) n := by
  have top (k : Nat) : ∃ i, i < k+1 ∧ ∀ j, j < k+1 → tally (P j) n ≤ tally (P i) n := by
    induction k with
    | zero =>
      refine ⟨0,by omega,?_⟩
      intro j lt; rw [show j=0 by omega]; exact Nat.le_refl _
    | succ k ih =>
      obtain ⟨i,lt,u⟩ := ih
      by_cases h : tally (P (k+1)) n ≤ tally (P i) n
      · refine ⟨i,by omega,?_⟩
        intro j hj
        by_cases b : j=k+1
        · rw [b]; exact h
        · exact u j (by omega)
      · refine ⟨k+1,by omega,?_⟩
        intro j hj
        by_cases b : j=k+1
        · rw [b]; exact Nat.le_refl _
        · have w := u j (by omega); omega
  obtain ⟨i,l,u⟩ := top (m-1)
  rw [show m-1+1=m by omega] at l u
  refine ⟨i,l,?_⟩
  have upper (k : Nat) (h : k ≤ m) :
      total (fun j => tally (P j) n) k ≤ k * tally (P i) n := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [total,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (u k (by omega))
  exact Nat.le_trans (full P m cover n) (upper m (Nat.le_refl _))

theorem often (P : Nat → Nat → Prop) (m : Nat) (all : ∀ n, ∃ c, c<m ∧ P c n) :
    ∃ c, c<m ∧ ∀ N, ∃ n, N ≤ n ∧ P c n := by
  classical
  induction m generalizing P with
  | zero => obtain ⟨_,h,_⟩ := all 0; omega
  | succ m ih =>
    by_cases late : ∀ N, ∃ n, N ≤ n ∧ P m n
    · exact ⟨m,by omega,late⟩
    have bound : ∃ N, ¬ ∃ n, N ≤ n ∧ P m n :=
      Classical.byContradiction fun h => late fun N => Classical.byContradiction fun w => h ⟨N,w⟩
    obtain ⟨N,stop⟩ := bound
    obtain ⟨c,l,k⟩ := ih (fun i j => P i (N+j)) (by
      intro j
      obtain ⟨u,hu,g⟩ := all (N+j)
      have ne : u ≠ m := fun z => stop ⟨N+j, by omega, z ▸ g⟩
      exact ⟨u,by omega,g⟩)
    refine ⟨c,by omega,?_⟩
    intro B
    obtain ⟨j,h,t⟩ := k B
    exact ⟨N+j,by omega,t⟩

/-- At scale i the entire packet is contained in [a,4a).
    Consecutive scale windows are disjoint. -/
def base (T p n i : Nat) : Nat := (T+p*wheel n+2)*4^i

theorem base_low (T p n i : Nat) : T+p*wheel n+2 ≤ base T p n i := by
  unfold base
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

theorem base_next (T p n i : Nat) : base T p n (i+1) = 4*base T p n i := by
  unfold base
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 4]

theorem packet_inside {T p n i r : Nat} {b : Bool}
    (hp : 0 < p) (h : Packet p r (p*wheel n) (base T p n i) b) :
    ∃ s, base T p n i ≤ s ∧ s+p*wheel n+1 < base T p n (i+1) ∧
      ∀ k, 0 < k → k ≤ n →
      ∃ t, s ≤ t ∧ t+p*k ≤ s+p*wheel n ∧ t%p=r ∧
        center (t+1) = false ∧ center (t+p*k+1) = false ∧
        east t=b ∧ east (t+p*k)= !b ∧
        west (center s) t ≠ west (center s) (t+p*k) ∧
        cell (t+1) 1 ≠ cell (t+p*k+1) 1 := by
  obtain ⟨s,lo,hi,_,_,_,hits⟩ := h
  refine ⟨s,lo,?_,?_⟩
  · rw [base_next]; have := base_low T p n i; omega
  intro k hk kn
  obtain ⟨t,l,u,w,_,_,rest⟩ := hits (p*k) (Nat.mul_pos hp hk)
    (Nat.dvd_mul_right _ _) (Nat.mul_dvd_mul_left p (wheel_div k n hk kn))
  exact ⟨t,l,u,w,rest⟩

def blocks (T p n : Nat) := T+p*wheel n+2

theorem horizon (T p n : Nat) :
    base T p n (blocks T p n) ≤ 8^(blocks T p n) := by
  have h (m : Nat) : m+1 ≤ 2^m := by
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  let k := blocks T p n
  have le : k ≤ 2^k := Nat.le_trans (Nat.le_succ k) (h k)
  change k * 4^k ≤ 8^k
  rw [show (8:Nat) = 2*4 by decide, Nat.mul_pow]
  exact Nat.mul_le_mul_right _ le

/-- One coordinate and one orientation, fixed before the list of lags.
    For arbitrarily large n, at least B/(2p) of B disjoint
    scale windows contain a simultaneous packet for p, 2p, ..., np. -/
theorem persistent_register {T p : Nat} (hp : 0<p) (per : Clock T p) :
    ∃ r, r<p ∧ ∃ b : Bool, ∀ N, ∃ n, N ≤ n ∧
      blocks T p n ≤ 2*p * tally (fun i => Packet p r (p*wheel n) (base T p n i) b) (blocks T p n) := by
  let test (k n i : Nat) := Packet p (if k<p then k else k-p) (p*wheel n)
    (base T p n i) (decide (p ≤ k))
  have cover (n i : Nat) : ∃ k, k<2*p ∧ test k n i := by
    have low := base_low T p n i
    obtain ⟨r,hr,b,h⟩ := every_scale per (base T p n i) (p*wheel n) (by omega)
      (Nat.mul_pos hp (wheel_pos n)) (Nat.dvd_mul_right _ _)
    cases b with
    | false =>
      refine ⟨r,by omega,?_⟩
      simpa [test,hr,show ¬ p ≤ r by omega] using h
    | true =>
      refine ⟨p+r,by omega,?_⟩
      simpa [test,show ¬ p+r<p by omega] using h
  obtain ⟨k,hk,h⟩ := often (fun k n => blocks T p n ≤ 2*p * tally (test k n) (blocks T p n)) (2*p)
    (fun n => pigeon (fun k => test k n) (2*p) (by omega) (cover n) (blocks T p n))
  exact ⟨if k<p then k else k-p,by split <;> omega,decide (p ≤ k),h⟩

/-- Where a mismatch in the visible gate starts or ends, the comparison
    at the second western cell changes. -/
def apart (q t : Nat) : Prop := orCol 0 t ≠ orCol 0 (t+q)

theorem second (t : Nat) : cell t (-2) =
    xor (xor (center (t+2)) (orCol 0 (t+1)))
        (xor (orCol 0 t) ((!center t) && center (t+1))) := by
  have h : cell t (-2) = xor (cell (t+1) (-1)) (cell t (-1) || center t) :=
    by simpa only [show (-1:Int)-1= -2 by decide, show (-1:Int)+1=0 by decide, center] using cell_left t (-1)
  have j (s : Nat) : cell s (-1) = xor (center (s+1)) (orCol 0 s) := cell_left s 0
  rw [h,j,j]
  congr 1
  unfold orCol center
  exact (show ∀ x y z : Bool, (xor z (x || y) || x) =
    xor (x || y) ((!x) && z) by decide) _ _ _

theorem boundary {T p q : Nat} (per : Clock T p) (mul : p ∣ q)
    (t : Nat) (ht : T ≤ t) :
    cell t (-2) ≠ cell (t+q) (-2) ↔ ¬ (apart q t ↔ apart q (t+1)) := by
  have h := many per mul (t+1) (by omega)
  have j := many per mul (t+2) (by omega)
  rw [Nat.add_right_comm t 1 q] at h
  rw [Nat.add_right_comm t 2 q] at j
  unfold apart
  rw [second,second,← j,← h,← many per mul t ht,Nat.add_right_comm t 1 q]
  exact (show ∀ a b c d e f g : Bool,
    xor (xor a b) (xor c ((!d) && e)) ≠ xor (xor a f) (xor g ((!d) && e)) ↔
      ¬ ((c ≠ g) ↔ (b ≠ f)) by decide) _ _ _ _ _ _ _

theorem to_left (P : Nat → Prop) (x y : Nat) (xy : x ≤ y) (start : ¬ P x)
    (on : P y) : ∃ l, x ≤ l ∧ l < y ∧ ¬ P l ∧ ∀ t, l < t → t ≤ y → P t := by
  classical
  induction y with
  | zero => exact (start (by rw [show x=0 by omega]; exact on)).elim
  | succ y ih =>
    by_cases h : P y
    · have ne : x ≠ y+1 := fun eq => start (by rw [eq]; exact on)
      obtain ⟨l,lo,hi,off,all⟩ := ih (by omega) h
      refine ⟨l,lo,by omega,off,?_⟩
      intro t a b
      by_cases last : t=y+1
      · rw [last]; exact on
      · exact all t a (by omega)
    · have ne : x ≠ y+1 := fun eq => start (by rw [eq]; exact on)
      exact ⟨y,by omega,by omega,h,fun t a b => by rw [show t=y+1 by omega]; exact on⟩

theorem to_right (P : Nat → Prop) (x y : Nat) (xy : x ≤ y) (on : P x)
    (stop : ¬ P y) : ∃ r, x ≤ r ∧ r < y ∧ ¬ P (r+1) ∧ ∀ t, x ≤ t → t ≤ r → P t := by
  obtain ⟨l,_,h,b,w⟩ := to_left (fun t => P (y-t)) 0 (y-x) (by omega)
    (by simpa using stop) (by simpa [Nat.sub_sub_self xy] using on)
  refine ⟨y-l-1,by omega,by omega,?_,?_⟩
  · rw [show y-l-1+1=y-l by omega]; exact b
  · intro t a z
    have fit := w (y-t) (by omega) (by omega)
    rw [show y-(y-t)=t by omega] at fit
    exact fit

/-- There is always a black anchor in the periodic tail, since the
    actual dot cannot have an eventually white center. -/
theorem black_anchor {T p : Nat} (hp : 0 < p) (per : Clock T p) (t : Nat) (ht : T ≤ t) :
    ∃ x, t ≤ x ∧ x < t+p ∧ center x = true := by
  classical
  apply Classical.byContradiction
  intro no
  apply center_not_eventually_constant
  refine ⟨t,false,?_⟩
  intro v hv
  let a := t + (v-t)%p
  have h : a < t+p := Nat.add_lt_add_left (Nat.mod_lt _ hp) _
  have low : t ≤ a := Nat.le_add_right _ _
  have eq : a + p*((v-t)/p) = v := by
    dsimp [a]
    rw [Nat.add_assoc, Nat.mod_add_div]
    omega
  have z := many per (Nat.dvd_mul_right p ((v-t)/p)) a (by omega)
  rw [eq] at z
  rw [← z]
  cases e : center a with
  | false => rfl
  | true => exact (no ⟨a,low,h,e⟩).elim

/-- Every hidden change belongs to an exact interval bracketed by two
    changes of cell -2 and no intervening ones. Endpoints are left-open. -/
def Bracket (q p v : Nat) : Prop :=
  ∃ l r, l < v ∧ v ≤ r ∧ r-l < p ∧
    cell l (-2) ≠ cell (l+q) (-2) ∧ cell r (-2) ≠ cell (r+q) (-2) ∧
    (∀ t, l < t → t < r → cell t (-2) = cell (t+q) (-2)) ∧
    (∀ t, l < t → t ≤ r → center t = false ∧
      cell t 1 ≠ cell (t+q) 1 ∧ cell t (-1) ≠ cell (t+q) (-1))

theorem bracket {T p q v : Nat} (hp : 0<p) (per : Clock T p) (mul : p ∣ q)
    (hv : T+p ≤ v) (gap : apart q v) : Bracket q p v := by
  obtain ⟨x,lo,hi,on⟩ := black_anchor hp per (v-p) (by omega)
  have off (t : Nat) (ht : T ≤ t) (b : center t = true) : ¬ apart q t := by
    have c := many per mul t ht
    unfold apart orCol
    change ¬ ((center t || _) ≠ (center (t+q) || _))
    rw [← c,b]
    simp
  have x0 : T ≤ x := by omega
  have x1 : ¬ apart q x := off x x0 on
  have x2 : ¬ apart q (x+p) := off _ (by omega) ((per x x0).trans on)
  obtain ⟨l,u,h,nl,left⟩ := to_left (apart q) x v (by omega) x1 gap
  obtain ⟨r,k,w,nr,right⟩ := to_right (apart q) v (x+p) (by omega) gap x2
  have inner (t : Nat) (a : l < t) (b : t ≤ r) : apart q t := by
    by_cases z : t ≤ v
    · exact left t a z
    · exact right t (by omega) b
  refine ⟨l,r,h,k,by omega,?_,?_,?_,?_⟩
  · apply (boundary per mul l (by omega)).mpr
    exact fun j => nl (j.mpr (inner _ (by omega) (by omega)))
  · apply (boundary per mul r (by omega)).mpr
    exact fun j => nr (j.mp (inner _ (by omega) (by omega)))
  · intro t a b
    apply Classical.byContradiction
    intro ne
    exact (boundary per mul t (by omega)).mp ne
      ⟨fun _ => inner _ (by omega) (by omega), fun _ => inner t a (by omega)⟩
  · intro t a b
    have bad := inner t a b
    have c := many per mul t (by omega)
    have z : center t = false := by
      cases eq : center t with
      | false => rfl
      | true => exact (off t (by omega) eq bad).elim
    have nx := many per mul (t+1) (by omega)
    rw [Nat.add_right_comm t 1 q] at nx
    refine ⟨z,?_,?_⟩
    · unfold apart orCol at bad
      change (center t || cell t 1) ≠ (center (t+q) || cell (t+q) 1) at bad
      rw [← c,z,Bool.false_or,Bool.false_or] at bad
      exact bad
    · have id (i : Nat) : cell i (-1) = xor (center (i+1)) (orCol 0 i) := cell_left i 0
      rw [id t,id (t+q),← nx]
      exact (show ∀ u x y : Bool, x ≠ y → xor u x ≠ xor u y by decide) _ _ _ bad

theorem packet_brackets {T p n i r : Nat} {b : Bool}
    (hp : 0 < p) (per : Clock T p)
    (h : Packet p r (p*wheel n) (base T p n i) b) :
    ∃ s, base T p n i ≤ s ∧ s+p*wheel n+1 < base T p n (i+1) ∧
      ∀ k, 0 < k → k ≤ n →
      ∃ t, s ≤ t ∧ t+p*k ≤ s+p*wheel n ∧ t%p=r ∧
        east t=b ∧ east (t+p*k)= !b ∧
        west (center s) t ≠ west (center s) (t+p*k) ∧
        Bracket (p*k) p (t+1) := by
  obtain ⟨s,lo,hi,all⟩ := packet_inside hp h
  refine ⟨s,lo,hi,?_⟩
  intro k pos le
  obtain ⟨t,l,u,ph,off,off',e,e',w,g⟩ := all k pos le
  have low := base_low T p n i
  have pd := Nat.le_mul_of_pos_right p (wheel_pos n)
  refine ⟨t,l,u,ph,e,e',w,bracket hp per (Nat.dvd_mul_right _ _) (by omega) ?_⟩
  unfold apart orCol
  rw [Nat.add_right_comm t 1 (p*k)]
  change (center (t+1) || cell (t+1) 1) ≠ (center (t+p*k+1) || cell (t+p*k+1) 1)
  rw [off,off',Bool.false_or,Bool.false_or]
  exact g

/-- The radius-two test on a crossed row.  The first time supplies the
    center and western half. The second time supplies the eastern half. -/
def mix1 (a b : Nat) := rule (cell a (-1)) (center a) (cell b 1)

def mix2 (a b : Nat) :=
  rule (west (center a) a) (mix1 a b) (xor (center a) (east b))

theorem crossed {a b : Nat} (w : center (a+1) = false) (d : east a ≠ east b) :
    mix1 a b ≠ center (a+1) ∨ mix2 a b ≠ center (a+2) := by
  by_cases h : mix1 a b = center (a+1)
  · right
    rw [pair w]
    unfold mix2 rule
    rw [h,w,Bool.false_or]
    exact (show ∀ l c x y : Bool,
      x ≠ y → xor l (xor c y) ≠ xor l (xor c x) by decide) _ _ _ _ d
  · exact .inl h

/-- Same-phase times on a proposed periodic tail cannot supply this
    cross, even when we ask only for the two marks in place of the cells. -/
theorem no_real_cross {T p q a b : Nat} (per : Clock T p) (mul : p ∣ q)
    (ha : T ≤ a) (w : center (a+1) = false) (d : east a ≠ east b) :
    ¬ (west (center a) (a+q) = west (center a) a ∧ east (a+q) = east b) := by
  rintro ⟨same,h⟩
  have x := many per mul (a+1) (by omega)
  have y := many per mul (a+2) (by omega)
  rw [Nat.add_right_comm a 1 q] at x
  rw [Nat.add_right_comm a 2 q] at y
  exact (launch (many per mul a ha) w (x.symm.trans w) y
    (by rw [h]; exact d)).1 same.symm

/-- An actual finite cancellation and its non-orbit crossed test. -/
def view (t : Nat) : List Bool :=
  [cell t (-2),cell t (-1),center t,cell t 1,cell t 2]

theorem example_5_9 :
    view 5 = [true,true,true,true,false] ∧ view 9 = [false,true,true,false,false] ∧
    [center 5,center 6,center 7] = [true,false,false] ∧
    [center 9,center 10,center 11] = [true,false,false] ∧
    east 5 ≠ east 9 ∧ west true 5 ≠ west true 9 ∧
    mix1 5 9 = false ∧ mix2 5 9 = true := by decide

end DotMarks
end
