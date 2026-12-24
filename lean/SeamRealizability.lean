import Mathlib

namespace Rule30Seam

/-- Wolfram Rule 30, with the neighborhood ordered (left, center, right). -/
def F (l c r : Bool) : Bool := Bool.xor l (c || r)

/-- A forward orbit on the full bi-infinite spatial lattice. -/
def Orbit (x : ℕ → ℤ → Bool) : Prop :=
  ∀ t i, x (t + 1) i = F (x t (i - 1)) (x t i) (x t (i + 1))

/-- A two-sided temporal orbit on the full bi-infinite spatial lattice. -/
def TwoSidedOrbit (x : ℤ → ℤ → Bool) : Prop :=
  ∀ t i, x (t + 1) i = F (x t (i - 1)) (x t i) (x t (i + 1))

theorem center_seam {x : ℕ → ℤ → Bool} (h : Orbit x) (t : ℕ) :
    x (t + 1) 0 = F (x t (-1)) (x t 0) (x t 1) := by
  simpa using h t 0

theorem east1_seam {x : ℕ → ℤ → Bool} (h : Orbit x) (t : ℕ) :
    x (t + 1) 1 = F (x t 0) (x t 1) (x t 2) := by
  simpa using h t 1

theorem east2_seam {x : ℕ → ℤ → Bool} (h : Orbit x) (t : ℕ) :
    x (t + 1) 2 = F (x t 1) (x t 2) (x t 3) := by
  simpa using h t 2

theorem west1_seam {x : ℕ → ℤ → Bool} (h : Orbit x) (t : ℕ) :
    x (t + 1) (-1) = F (x t (-2)) (x t (-1)) (x t 0) := by
  simpa using h t (-1)

/-- The left neighbour is always uniquely solvable. -/
theorem left_extension (n c r : Bool) :
    ∃ l : Bool, n = F l c r := by
  cases n <;> cases c <;> cases r <;> decide

/-- Existence of a right neighbour has a genuine hypothesis when the current
bit is black. This is the exact local one-column extension criterion. -/
theorem right_extension_iff (a b n : Bool) :
    (∃ r : Bool, n = F a b r) ↔ (b = true → n = !a) := by
  cases a <;> cases b <;> cases n <;> decide

/-- Explicit choice of the left neighbour. -/
theorem left_extension_choice (n c r : Bool) :
    n = F (Bool.xor n (c || r)) c r := by
  cases n <;> cases c <;> cases r <;> decide

/-- Explicit choice of the right neighbour in the white-current case. -/
theorem right_extension_choice (a n : Bool) :
    n = F a false (Bool.xor a n) := by
  cases a <;> cases n <;> decide

/-- The pointwise right-extension conditions for all times are also sufficient
for the existence of one abstract right-neighbour trajectory. They do not say
that this new trajectory itself has a right extension. -/
theorem sequence_right_extension_iff {τ : Type} (a b n : τ → Bool) :
    (∃ r : τ → Bool, ∀ t, n t = F (a t) (b t) (r t)) ↔
      (∀ t, b t = true → n t = !(a t)) := by
  constructor
  · rintro ⟨r, hr⟩ t hb
    exact (right_extension_iff (a t) (b t) (n t)).mp ⟨r t, hr t⟩ hb
  · intro h
    refine ⟨fun t => if b t = true then false else Bool.xor (a t) (n t), ?_⟩
    intro t
    cases hb : b t with
    | false => simpa [hb] using right_extension_choice (a t) (n t)
    | true =>
      have hn := h t hb
      simpa [F, hb] using hn

/-- Given arbitrary center and W1 trajectories, these recursively defined
columns fill the whole west half-plane. Index n denotes spatial column -n. -/
def westColumn (c w : ℤ → Bool) : ℕ → ℤ → Bool
  | 0 => c
  | 1 => w
  | n + 2 => fun t => Bool.xor (westColumn c w (n + 1) (t + 1))
      ((westColumn c w (n + 1) t) || (westColumn c w n t))

/-- Every prescribed W1 trajectory has the required westward extensions;
there is no additional black-current hypothesis on the left-permutive side. -/
theorem westColumn_seam (c w : ℤ → Bool) (n : ℕ) (t : ℤ) :
    westColumn c w (n + 1) (t + 1) =
      F (westColumn c w (n + 2) t) (westColumn c w (n + 1) t)
        (westColumn c w n t) := by
  simpa [westColumn] using left_extension_choice
    (westColumn c w (n + 1) (t + 1)) (westColumn c w (n + 1) t)
    (westColumn c w n t)

/-- The two-sided infinite counterexample. Its time intervals are
`t < 0`, `t = 0`, `t = 1`, and `2 ≤ t`. -/
def rogueC (t : ℤ) : Bool := if 1 ≤ t then true else false
def rogueW (t : ℤ) : Bool := if t < 0 then true else false
def rogueE1 (t : ℤ) : Bool := if t < 2 then true else false
def rogueE2 (t : ℤ) : Bool := if 2 ≤ t then true else false
def rogueE3 (t : ℤ) : Bool := if t < 1 then true else false

/-- Any white run of the rogue center that ends in a black cell must end at
time 1. Here w is an integer purely to keep interval arithmetic direct. -/
theorem rogue_white_run_end (t w : ℤ) (hw : 1 ≤ w)
    (hwhite : ∀ k : ℤ, 0 ≤ k → k < w → rogueC (t + k) = false)
    (hblack : rogueC (t + w) = true) : t + w = 1 := by
  have ht := hwhite 0 (by omega) (by omega)
  simp [rogueC] at ht hblack
  have hle : t + w ≤ 1 := by
    by_contra h
    have h1 := hwhite (1 - t) (by omega) (by omega)
    have hidx : t + (1 - t) = 1 := by ring
    rw [hidx] at h1
    norm_num [rogueC] at h1
  omega

/-- On every such white run, E1 is identically black. This is stronger than
its claimed nondecreasing property. -/
theorem rogue_white_run_E1 (t w : ℤ) (hw : 1 ≤ w)
    (hwhite : ∀ k : ℤ, 0 ≤ k → k < w → rogueC (t + k) = false)
    (hblack : rogueC (t + w) = true) (s : ℤ) (_hts : t ≤ s)
    (hsw : s ≤ t + w) : rogueE1 s = true := by
  have hend := rogue_white_run_end t w hw hwhite hblack
  have hs : s < 2 := by omega
  simp [rogueE1, hs]

/-- The W1 prefix before its last bit is identically black, hence is
nondecreasing and lies in the explicit Claim-1 candidate family. -/
theorem rogue_white_run_W_prefix (t w : ℤ) (hw : 1 ≤ w)
    (hwhite : ∀ k : ℤ, 0 ≤ k → k < w → rogueC (t + k) = false)
    (hblack : rogueC (t + w) = true) (s : ℤ) (_hts : t ≤ s)
    (hsw : s ≤ t + w - 2) : rogueW s = true := by
  have hend := rogue_white_run_end t w hw hwhite hblack
  have hs : s < 0 := by omega
  simp [rogueW, hs]

/-- The final W1 bit is white, exactly as the ratchet requires. -/
theorem rogue_white_run_W_last (t w : ℤ) (hw : 1 ≤ w)
    (hwhite : ∀ k : ℤ, 0 ≤ k → k < w → rogueC (t + k) = false)
    (hblack : rogueC (t + w) = true) : rogueW (t + w - 1) = false := by
  have hend := rogue_white_run_end t w hw hwhite hblack
  have hs : t + w - 1 = 0 := by omega
  rw [hs]
  decide

/-- Claim 2 is vacuous for the rogue center: its black tail has no isolated
black cell. -/
theorem rogue_no_isolated_black (t : ℤ) :
    ¬ (rogueC (t - 1) = false ∧ rogueC t = true ∧ rogueC (t + 1) = false) := by
  rintro ⟨hp, hc, hn⟩
  simp [rogueC] at hp hc hn
  omega

theorem rogue_center_seam (t : ℤ) :
    rogueC (t + 1) = F (rogueW t) (rogueC t) (rogueE1 t) := by
  simp only [rogueC, rogueW, rogueE1]
  split_ifs <;> simp_all [F] <;> omega

theorem rogue_east1_seam (t : ℤ) :
    rogueE1 (t + 1) = F (rogueC t) (rogueE1 t) (rogueE2 t) := by
  simp only [rogueC, rogueE1, rogueE2]
  split_ifs <;> simp_all [F] <;> omega

/-- Even the next east recurrence holds for an explicitly supplied E3. -/
theorem rogue_east2_seam (t : ℤ) :
    rogueE2 (t + 1) = F (rogueE1 t) (rogueE2 t) (rogueE3 t) := by
  simp only [rogueE1, rogueE2, rogueE3]
  split_ifs <;> simp_all [F] <;> omega

/-- No full Rule 30 orbit realizes the rogue c,W1,E1,E2 columns.
The E2 equations at t=0,1 force E3(0)=true and E3(1)=false, whereas
the E3 equation at t=0 forces E3(1)=E3(0). -/
theorem rogue_not_realizable :
    ¬ ∃ x : ℤ → ℤ → Bool, TwoSidedOrbit x ∧
      (∀ t, x t 0 = rogueC t) ∧
      (∀ t, x t (-1) = rogueW t) ∧
      (∀ t, x t 1 = rogueE1 t) ∧
      (∀ t, x t 2 = rogueE2 t) := by
  rintro ⟨x, hx, hc, hw, ha, hb⟩
  have h20 := hx 0 2
  have h21 := hx 1 2
  have h30 := hx 0 3
  have hc0 := hc 0
  have hc1 := hc 1
  have ha0 := ha 0
  have ha1 := ha 1
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  norm_num [rogueC, rogueE1, rogueE2] at hc0 hc1 ha0 ha1 hb0 hb1 hb2
  norm_num at h20 h21 h30
  rw [ha0, hb0, hb1] at h20
  rw [ha1, hb1, hb2] at h21
  rw [hb0] at h30
  norm_num [F] at h20 h21 h30
  cases h03 : x 0 3 <;> cases h13 : x 1 3 <;>
    simp [h03, h13] at h20 h21 h30

/-- In particular, satisfying the displayed center/E1 recurrences (and even
an additional E2 recurrence) does not make abstract seam data an orbit. -/
theorem exists_infinite_seam_data_without_orbit :
    ∃ c w a b d : ℤ → Bool,
      (∀ t, c (t + 1) = F (w t) (c t) (a t)) ∧
      (∀ t, a (t + 1) = F (c t) (a t) (b t)) ∧
      (∀ t, b (t + 1) = F (a t) (b t) (d t)) ∧
      ¬ ∃ x : ℤ → ℤ → Bool, TwoSidedOrbit x ∧
        (∀ t, x t 0 = c t) ∧
        (∀ t, x t (-1) = w t) ∧
        (∀ t, x t 1 = a t) ∧
        (∀ t, x t 2 = b t) := by
  refine ⟨rogueC, rogueW, rogueE1, rogueE2, rogueE3,
    rogue_center_seam, rogue_east1_seam, rogue_east2_seam, ?_⟩
  exact rogue_not_realizable

/-- The same obstruction applies to the original forward-time coordinates. -/
theorem rogue_not_realizable_forward :
    ¬ ∃ x : ℕ → ℤ → Bool, Orbit x ∧
      (∀ t, x t 0 = rogueC t) ∧
      (∀ t, x t (-1) = rogueW t) ∧
      (∀ t, x t 1 = rogueE1 t) ∧
      (∀ t, x t 2 = rogueE2 t) := by
  rintro ⟨x, hx, hc, hw, ha, hb⟩
  have h20 := hx 0 2
  have h21 := hx 1 2
  have h30 := hx 0 3
  have ha0 := ha 0
  have ha1 := ha 1
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  norm_num [rogueE1, rogueE2] at ha0 ha1 hb0 hb1 hb2
  norm_num at h20 h21 h30
  rw [ha0, hb0, hb1] at h20
  rw [ha1, hb1, hb2] at h21
  rw [hb0] at h30
  norm_num [F] at h20 h21 h30
  cases h03 : x 0 3 <;> cases h13 : x 1 3 <;>
    simp [h03, h13] at h20 h21 h30

/-- Forward-time version of the infinite counterexample, using the restrictions
of the same two-sided seam data to ℕ. -/
theorem exists_forward_seam_data_without_orbit :
    ∃ c w a b d : ℕ → Bool,
      (∀ t, c (t + 1) = F (w t) (c t) (a t)) ∧
      (∀ t, a (t + 1) = F (c t) (a t) (b t)) ∧
      (∀ t, b (t + 1) = F (a t) (b t) (d t)) ∧
      ¬ ∃ x : ℕ → ℤ → Bool, Orbit x ∧
        (∀ t, x t 0 = c t) ∧
        (∀ t, x t (-1) = w t) ∧
        (∀ t, x t 1 = a t) ∧
        (∀ t, x t 2 = b t) := by
  refine ⟨(fun t => rogueC t), (fun t => rogueW t), (fun t => rogueE1 t),
    (fun t => rogueE2 t), (fun t => rogueE3 t), ?_, ?_, ?_, ?_⟩
  · intro t
    simpa using rogue_center_seam (t : ℤ)
  · intro t
    simpa using rogue_east1_seam (t : ℤ)
  · intro t
    simpa using rogue_east2_seam (t : ℤ)
  · exact rogue_not_realizable_forward

/-- A sharper forward counterexample after projecting away all east states. -/
def gapC (t : ℕ) : Bool := if t = 2 then true else false
def gapW (t : ℕ) : Bool := if t = 2 then true else false
def gapE1 (t : ℕ) : Bool := if t = 1 ∨ t = 2 then true else false
def gapE2 (t : ℕ) : Bool := if t = 0 ∨ t = 1 then true else false
def gapE3 (t : ℕ) : Bool := if t = 2 then true else false

theorem gap_center_seam (t : ℕ) :
    gapC (t + 1) = F (gapW t) (gapC t) (gapE1 t) := by
  simp only [gapC, gapW, gapE1]
  split_ifs <;> simp_all [F]

theorem gap_east1_seam (t : ℕ) :
    gapE1 (t + 1) = F (gapC t) (gapE1 t) (gapE2 t) := by
  simp only [gapC, gapE1, gapE2]
  split_ifs <;> simp_all [F]

theorem gap_east2_seam (t : ℕ) :
    gapE2 (t + 1) = F (gapE1 t) (gapE2 t) (gapE3 t) := by
  simp only [gapE1, gapE2, gapE3]
  split_ifs <;> simp_all [F]

/-- No orbit has c=W1=the single spike at time 2. Unlike the rogue example,
this quantifies away every auxiliary east trajectory. -/
theorem gap_not_realizable_projected :
    ¬ ∃ x : ℕ → ℤ → Bool, Orbit x ∧
      (∀ t, x t 0 = gapC t) ∧ (∀ t, x t (-1) = gapW t) := by
  rintro ⟨x, hx, hc, hw⟩
  have ha0 : x 0 1 = false := by
    simpa [hc, hw, gapC, gapW, F] using center_seam hx 0
  have ha1 : x 1 1 = true := by
    simpa [hc, hw, gapC, gapW, F] using center_seam hx 1
  have ha3 : x 3 1 = false := by
    simpa [hc, hw, gapC, gapW, F] using center_seam hx 3
  have ha4 : x 4 1 = false := by
    simpa [hc, hw, gapC, gapW, F] using center_seam hx 4
  have ha5 : x 5 1 = false := by
    simpa [hc, hw, gapC, gapW, F] using center_seam hx 5
  have hb0 : x 0 2 = true := by
    simpa [hc, ha0, ha1, gapC, F] using east1_seam hx 0
  have ha2 : x 2 1 = true := by
    simpa [hc, ha1, gapC, F] using east1_seam hx 1
  have hb3 : x 3 2 = false := by
    simpa [hc, ha3, ha4, gapC, F] using east1_seam hx 3
  have hb4 : x 4 2 = false := by
    simpa [hc, ha4, ha5, gapC, F] using east1_seam hx 4
  have hb1 : x 1 2 = true := by
    simpa [ha0, hb0, F] using east2_seam hx 0
  have hb2 : x 2 2 = false := by
    simpa [ha1, hb1, F] using east2_seam hx 1
  have hd2 : x 2 3 = true := by
    simpa [ha2, hb2, hb3, F] using east2_seam hx 2
  have hd3 : x 3 3 = false := by
    simpa [ha3, hb3, hb4, F] using east2_seam hx 3
  have h := hx 2 3
  norm_num at h
  rw [hb2, hd2, hd3] at h
  simp [F] at h

/-- Thus even existential projection of the three local recurrences onto
(c,W1) admits an infinite forward pair with no orbit realization. -/
theorem exists_projected_seam_data_without_orbit :
    ∃ c w a b d : ℕ → Bool,
      (∀ t, c (t + 1) = F (w t) (c t) (a t)) ∧
      (∀ t, a (t + 1) = F (c t) (a t) (b t)) ∧
      (∀ t, b (t + 1) = F (a t) (b t) (d t)) ∧
      ¬ ∃ x : ℕ → ℤ → Bool, Orbit x ∧
        (∀ t, x t 0 = c t) ∧ (∀ t, x t (-1) = w t) := by
  exact ⟨gapC, gapW, gapE1, gapE2, gapE3, gap_center_seam,
    gap_east1_seam, gap_east2_seam, gap_not_realizable_projected⟩

/-- A white run of the spike center ending in black is exactly one of the
runs (t,w)=(0,2) or (1,1). -/
theorem gap_white_run_shape (t w : ℕ) (hw : 1 ≤ w)
    (hwhite : ∀ k : ℕ, k < w → gapC (t + k) = false)
    (hblack : gapC (t + w) = true) :
    (t = 0 ∧ w = 2) ∨ (t = 1 ∧ w = 1) := by
  have ht := hwhite 0 (by omega)
  simp [gapC] at ht hblack
  omega

/-- The two possible white runs have respectively E1 words 011 and 11.
The length-two W1 word is 01, hence its one-bit prefix is nondecreasing and
its last two bits satisfy W1(0) ≤ ¬W1(1). -/
theorem gap_long_white_run_ratchet :
    gapE1 0 ≤ gapE1 1 ∧ gapE1 1 ≤ gapE1 2 ∧ gapW 0 ≤ !gapW 1 := by
  decide

theorem gap_short_white_run_ratchet : gapE1 1 ≤ gapE1 2 := by
  decide

/-- The isolated-black requirements hold at the only possible black time. -/
theorem gap_claim2 (tB : ℕ) (hblack : gapC tB = true) :
    gapE1 (tB - 1) = true ∧ gapE1 tB = true ∧ gapE1 (tB + 1) = false ∧
      gapW (tB + 1) = gapC (tB + 2) := by
  simp [gapC] at hblack
  subst tB
  decide

#print axioms center_seam
#print axioms east1_seam
#print axioms east2_seam
#print axioms west1_seam
#print axioms left_extension
#print axioms left_extension_choice
#print axioms right_extension_iff
#print axioms right_extension_choice
#print axioms sequence_right_extension_iff
#print axioms westColumn_seam
#print axioms rogue_white_run_end
#print axioms rogue_white_run_E1
#print axioms rogue_white_run_W_prefix
#print axioms rogue_white_run_W_last
#print axioms rogue_no_isolated_black
#print axioms rogue_center_seam
#print axioms rogue_east1_seam
#print axioms rogue_east2_seam
#print axioms rogue_not_realizable
#print axioms exists_infinite_seam_data_without_orbit
#print axioms rogue_not_realizable_forward
#print axioms exists_forward_seam_data_without_orbit
#print axioms gap_center_seam
#print axioms gap_east1_seam
#print axioms gap_east2_seam
#print axioms gap_not_realizable_projected
#print axioms exists_projected_seam_data_without_orbit
#print axioms gap_white_run_shape
#print axioms gap_long_white_run_ratchet
#print axioms gap_short_white_run_ratchet
#print axioms gap_claim2

end Rule30Seam
