import Mathlib

namespace Rule30Audit

/-- Wolfram's Rule 30 local map, with `true` representing a black cell. -/
def F (l c r : Bool) : Bool := l.xor (c || r)

/-- The center seam equation, where `W₁`, `c`, and `E₁` are the cells at
horizontal coordinates -1, 0, and 1. -/
def CenterSeam (c W₁ E₁ : ℕ → Bool) : Prop :=
  ∀ t, c (t + 1) = F (W₁ t) (c t) (E₁ t)

/-- The seam equation at horizontal coordinate 1. -/
def EastSeam (c E₁ E₂ : ℕ → Bool) : Prop :=
  ∀ t, E₁ (t + 1) = F (c t) (E₁ t) (E₂ t)

/-- A completely local form of Claim 2.  The two `d` variables are the
unconstrained E₂ values.  No east-state hypothesis beyond the seam equations
is used. -/
theorem claim2_local
    (c₀ c₁ c₂ c₃ w₀ w₁ w₂ e₀ e₁ e₂ d₀ d₁ : Bool)
    (hcenter₀ : c₁ = F w₀ c₀ e₀)
    (hcenter₁ : c₂ = F w₁ c₁ e₁)
    (hcenter₂ : c₃ = F w₂ c₂ e₂)
    (heast₀ : e₁ = F c₀ e₀ d₀)
    (heast₁ : e₂ = F c₁ e₁ d₁)
    (hc₀ : c₀ = false) (hc₁ : c₁ = true) (hc₂ : c₂ = false)
    (hw₀ : w₀ = false) :
    e₀ = true ∧ e₁ = true ∧ e₂ = false ∧ w₁ = true ∧ w₂ = c₃ := by
  revert c₀ c₁ c₂ c₃ w₀ w₁ w₂ e₀ e₁ e₂ d₀ d₁
  decide

/-- Claim 2 with `s = tB - 1`.  In particular, the last conjunct is
`W₁(s+2) = c(s+3)`, i.e. `W₁(tB+1) = c(tB+2)`.  The penultimate
conjunct records the additionally forced value `W₁(tB) = true`. -/
theorem claim2_seam
    (c W₁ E₁ E₂ : ℕ → Bool)
    (hcenter : CenterSeam c W₁ E₁) (heast : EastSeam c E₁ E₂)
    (s : ℕ)
    (hc₀ : c s = false) (hc₁ : c (s + 1) = true)
    (hc₂ : c (s + 2) = false) (hw₀ : W₁ s = false) :
    E₁ s = true ∧ E₁ (s + 1) = true ∧ E₁ (s + 2) = false ∧
      W₁ (s + 1) = true ∧ W₁ (s + 2) = c (s + 3) := by
  exact claim2_local
    (c s) (c (s + 1)) (c (s + 2)) (c (s + 3))
    (W₁ s) (W₁ (s + 1)) (W₁ (s + 2))
    (E₁ s) (E₁ (s + 1)) (E₁ (s + 2)) (E₂ s) (E₂ (s + 1))
    (hcenter s) (hcenter (s + 1)) (hcenter (s + 2))
    (heast s) (heast (s + 1)) hc₀ hc₁ hc₂ hw₀

/-- Claim 2 in the original `tB` indexing. -/
theorem claim2_tB
    (c W₁ E₁ E₂ : ℕ → Bool)
    (hcenter : CenterSeam c W₁ E₁) (heast : EastSeam c E₁ E₂)
    (tB : ℕ)
    (hc_before : c (tB - 1) = false) (hc_at : c tB = true)
    (hc_after : c (tB + 1) = false) (hw_before : W₁ (tB - 1) = false) :
    E₁ (tB - 1) = true ∧ E₁ tB = true ∧ E₁ (tB + 1) = false ∧
      W₁ tB = true ∧ W₁ (tB + 1) = c (tB + 2) := by
  cases tB with
  | zero =>
      simp only [Nat.zero_sub] at hc_before
      rw [hc_before] at hc_at
      contradiction
  | succ n =>
      simpa only [Nat.add_sub_cancel] using
        (claim2_seam c W₁ E₁ E₂ hcenter heast n
          (by simpa only [Nat.add_sub_cancel] using hc_before)
          hc_at hc_after
          (by simpa only [Nat.add_sub_cancel] using hw_before))

#print axioms claim2_local
#print axioms claim2_seam
#print axioms claim2_tB

end Rule30Audit
