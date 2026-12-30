module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30StratifiedStripCertificates
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30MaskedJen

/-!
# Two visits after 0110000, at least nineteen more white ticks and seven arbitrary letters

Use the public bit-parallel strip calculus. The same filler is read on both visits.
After the first trigger and gap, V contains every possible ten-cell eastern strip.
Either it decides the tail already, or the tail and next gap send V into the smaller
set B, which decides that tail. The sets are closed under further white ticks.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoVisits
open Rule30Jen Rule30Realization Rule30StratifiedStripCertificates
open Rule30StripCertificates (fullSet)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def trigger : List Bool := [false,true,true,false,false,false,false]
def W : Nat := 0xa022222aa022222828280222a82a222aaa2aa00a2820022228288222a82a2202a82a2222a22222282828802228280222aa2aa0222828022228288222a82a222220288222a022222828280222a022222882222008282002222028822228280202a82a2222222222282028802228280222aa0aa0222828022228288222a82a2222
def V : Nat := 0x20000000200000002000000000000000000000002000000020000000200000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000002000000020000000200000000000000020000000000000002000000020000000200000
def B : Nat := 0x20000000200000002000000000000000000000002000000020000000000000002000000020000000000000002000000000000000200000002000000020000000200000002000000020000000000000000000000020000000000000000000000000000000200000000000000020000000000000002000000020000000200000
def tail (u : List Bool) := u ++ trigger

theorem trigger_image : subMask (fApplyWord 10 trigger (fullSet 10)) W = true := by
  decide +kernel
theorem start_high : allBit0True 10 W = true := by decide +kernel
theorem after19 : subMask (fIterN 10 false 19 W) V = true := by decide +kernel
theorem stayV : subMask (fimage 10 false V) V = true := by decide +kernel
theorem stayB : subMask (fimage 10 false B) B = true := by decide +kernel

def enough (u : List Bool) : Bool :=
  checkWordConst 10 (tail u) V ||
    (subMask (fIterN 10 false 19 (fApplyWord 10 (tail u) V)) B &&
     checkWordConst 10 (tail u) B)

theorem all_seven : (allLists 7).all enough = true := by decide +kernel

theorem split (u : List Bool) (hu : u.length = 7) :
    checkWordConst 10 (tail u) V = true ∨
      subMask (fIterN 10 false 19 (fApplyWord 10 (tail u) V)) B = true ∧
      checkWordConst 10 (tail u) B = true := by
  have h := List.all_eq_true.mp all_seven u (hu ▸ mem_allLists u)
  simpa only [enough, Bool.or_eq_true, Bool.and_eq_true] using h

def Reads (x : Int → Bool) (a : Nat) (w : List Bool) : Prop :=
  ∀ i, i < w.length → evol x (a+i) 0 = w.getD i false

def Window (x : Int → Bool) (a s : Nat) (u : List Bool) : Prop :=
  Reads x a trigger ∧ (∀ i, i < s → evol x (a+7+i) 0 = false) ∧
    Reads x (a+7+s) (tail u)

def Has (x : Int → Bool) (t S : Nat) : Prop :=
  ∃ r, EncAt x 10 t 0 r ∧ S.testBit r = true

variable {x y : Int → Bool} {t v a b s S : Nat} {w u : List Bool}

theorem move (h : Has x t S) (d : Reads x t w) :
    Has x (t+w.length) (fApplyWord 10 w S) := by
  obtain ⟨r,hr,hS⟩ := h
  exact encAt_fApplyWord w t r S hr hS d

theorem firstW (h : Reads x t trigger) : Has x (t+7) W := by
  have he := encAt_encRowAt x 10 t 0
  have h0 : Has x t (fullSet 10) :=
    ⟨_, he, (testBit_fullSet _ _).trans (decide_eq_true he.1)⟩
  obtain ⟨r,hr,hS⟩ := move h0 h
  exact ⟨r,hr,subMask_mem trigger_image hS⟩

theorem high (h : Has x t W) : evol x t 1 = true := by
  obtain ⟨r,hr,hS⟩ := h
  obtain ⟨d,hd⟩ := constBit0_exists 10 W (by decide +kernel)
  have hh : true = d := hd 1 (by decide) (by decide +kernel)
  exact (hr.2 0 (by decide)).symm.trans ((hd r hr.1 hS).trans hh.symm)

theorem filler (hs : 19 ≤ s) (h : Window x a s u) : Has x (a+7+s) V := by
  obtain ⟨r,hr,hS⟩ := firstW h.1
  exact encAt_ge_run false 19 W V after19 stayV hs hr hS h.2.1

theorem promoted (hu : u.length = 7) (hs : 19 ≤ s)
    (promote : subMask (fIterN 10 false 19 (fApplyWord 10 (tail u) V)) B = true)
    (h0 : Window x a s u) (h : Window x (a+(s+14)) s u) :
    Has x (a+(s+14)+7+s) B := by
  have z := move (filler hs h0) h0.2.2
  have le : (tail u).length = 14 := by simp [tail,hu,trigger]
  rw [le, show a+7+s+14 = a+(s+14)+7 by omega] at z
  obtain ⟨r,hr,hS⟩ := z
  exact encAt_ge_run false 19 _ B promote stayB hs hr hS h.2.1

theorem prefixAt (h : Has x t S) (d : Reads x t w) (i : Nat) (hi : i < w.length) :
    Has x (t+i) (fApplyWord 10 (w.take i) S) := by
  have sub : Reads x t (w.take i) := by
    intro k hk
    rw [List.length_take] at hk
    rw [getD_take w i k (by omega)]
    exact d k (by omega)
  have z := move h sub
  rw [List.length_take, Nat.min_eq_left (by omega)] at z
  exact z

theorem read_eq (hc : checkWordConst 10 w S = true)
    (ha : Has x t S) (da : Reads x t w) (hb : Has y v S) (db : Reads y v w)
    (i : Nat) (hi : i < w.length) (hw : w.getD i false = false) :
    evol x (t+i) 1 = evol y (v+i) 1 := by
  obtain ⟨r,hr,br⟩ := prefixAt ha da i hi
  obtain ⟨q,hq,bq⟩ := prefixAt hb db i hi
  obtain ⟨d,hd⟩ := constBit0_exists 10 _ (checkWordConst_ok 10 w S i hc hi hw)
  exact ((hr.2 0 (by decide)).symm.trans (hd r hr.1 br)).trans
    ((hd q hq.1 bq).symm.trans (hq.2 0 (by decide)))

theorem lock (hu : u.length = 7) (hs : 19 ≤ s)
    (h0 : Window x a s u) (h : Window x (a+(s+14)) s u)
    (k0 : Window y b s u) (k : Window y (b+(s+14)) s u)
    (i : Nat) (hi : i < s+14) (hw : evol x (a+(s+14)+7+i) 0 = false) :
    evol x (a+(s+14)+7+i) 1 = evol y (b+(s+14)+7+i) 1 := by
  by_cases e : i < s
  · exact (Rule30FiniteBlackRuns.black_stays x 0 _ s h.2.1 (high (firstW h.1)) i
      (by omega)).trans
      (Rule30FiniteBlackRuns.black_stays y 0 _ s k.2.1 (high (firstW k.1)) i (by omega)).symm
  have le : (tail u).length = 14 := by simp [tail,hu,trigger]
  have hi' : i-s < (tail u).length := by omega
  rw [show a+(s+14)+7+i = a+(s+14)+7+s+(i-s) by omega] at hw ⊢
  rw [show b+(s+14)+7+i = b+(s+14)+7+s+(i-s) by omega]
  rw [h.2.2 _ hi'] at hw
  rcases split u hu with easy | ⟨carry,hard⟩
  · exact read_eq easy (filler hs h) h.2.2 (filler hs k) k.2.2 _ hi' hw
  · exact read_eq hard (promoted hu hs carry h0 h) h.2.2
      (promoted hu hs carry k0 k) k.2.2 _ hi' hw

theorem by_second (hu : u.length = 7) (hs : 19 ≤ s)
    (rep : ∀ n, Window x (a+n*(s+14)) s u)
    (t : Nat) (ht : a+(s+14)+7 ≤ t) (hw : evol x t 0 = false) :
    evol x (t+(s+14)) 1 = evol x t 1 := by
  let n := (t-(a+(s+14)+7)) / (s+14)
  let i := (t-(a+(s+14)+7)) % (s+14)
  have hi : i < s+14 := Nat.mod_lt _ (by omega)
  have he : i+n*(s+14) = t-(a+(s+14)+7) := by
    rw [Nat.mul_comm n]
    exact Nat.mod_add_div _ _
  have h1 := rep (n+1)
  have h2 := rep (n+2)
  rw [Nat.succ_mul, ← Nat.add_assoc] at h1
  rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc a (n*(s+14)) (s+14)] at h2
  have eq : a+n*(s+14)+(s+14)+7+i = t := by omega
  have eq' : a+n*(s+14)+(s+14)+(s+14)+7+i = t+(s+14) := by omega
  have z := lock hu hs (rep n) h1 h1 h2 i hi (by rw [eq]; exact hw)
  rw [eq, eq'] at z
  exact z.symm

/-- A single occurrence within the supposed periodic tail suffices. -/
theorem exclude (hu : u.length = 7) (hs : 19 ≤ s)
    (h : Reads seed a trigger)
    (zeros : ∀ i, i < s → cell (a+7+i) 0 = false)
    (f : Reads seed (a+7+s) u) :
    ¬ ∀ t, a ≤ t → cell (t+(s+14)) 0 = cell t 0 := by
  intro per
  have shift (t : Nat) (ht : a ≤ t) :
      evol seed (t+(s+14)) 0 = evol seed t 0 := by
    rw [evol_seed, evol_seed, per t ht]
  have rep : ∀ n, Window seed (a+n*(s+14)) s u := by
    intro n
    induction n with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero]
      refine ⟨h, fun i hi => (evol_seed _ _).trans (zeros i hi), ?_⟩
      intro i hi
      simp only [tail,List.length_append] at hi
      unfold tail
      rw [List.getD_eq_getElem?_getD]
      by_cases e : i < u.length
      · rw [List.getElem?_append_left e, ← List.getD_eq_getElem?_getD]
        exact f _ e
      · rw [List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
          show a+7+s+i = a+(i-u.length)+(s+14) by omega, shift _ (by omega)]
        exact h _ (by omega)
    | succ n ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      refine ⟨?_,?_,?_⟩
      · intro i hi
        rw [Nat.add_right_comm, shift _ (by omega)]
        exact ih.1 i hi
      · intro i hi
        rw [show a+n*(s+14)+(s+14)+7+i = a+n*(s+14)+7+i+(s+14) by omega, shift _ (by omega)]
        exact ih.2.1 i hi
      · intro i hi
        rw [show a+n*(s+14)+(s+14)+7+s+i = a+n*(s+14)+7+s+i+(s+14) by omega, shift _ (by omega)]
        exact ih.2.2 i hi
  apply Rule30MaskedJen.masked_jen_center (by omega : 0 < s+14) per (a+(s+14)+7)
  intro t ht hw
  rw [← evol_seed, ← evol_seed]
  exact by_second hu hs rep t ht ((evol_seed _ _).trans hw)

end Ruliology.CellularAutomata.Rule30TwoVisits
