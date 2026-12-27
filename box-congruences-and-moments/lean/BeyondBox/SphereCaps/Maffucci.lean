module

public import BeyondBox.SphereCaps.Consequences

/-!
# Specialization to the cap hypothesis in the random-wave literature
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

/-- Conjecture 1.5 in Maffucci (2017), with the threshold made explicit. -/
def Maffucci15 : Prop :=
  ∀ (δ ε : ℝ), 0 < δ → 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (z : Vec ℝ) (r : ℝ), 1 ≤ R → 0 ≤ r → r < R ^ (1-δ) →
      ((cap Form.round 0 R z r).ncard : ℝ) ≤ C * R^ε * (1+r^2/R)

theorem maffucci_premise (h : BourgainRudnick) : Maffucci15 := by
  intro δ ε hδ hε
  obtain ⟨C,hC,h⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro R z r hR hr ht
  exact h R z r hR hr (ht.le.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hR (show 1-δ ≤ 1 by linarith)))

/-- This describes a variance sequence already normalized by dividing
the nodal count by the square root of the energy. -/
def VarianceBound (V : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    m % 8 ≠ 0 → m % 8 ≠ 4 → m % 8 ≠ 7 → V m ≤ C * (m : ℝ)^(-(1/4)+ε)

/-- The probability-theoretic implication of Maffucci, Theorem 1.6, is
external. Its cap hypothesis is discharged by the geometric estimate. -/
theorem random_wave {V : ℕ → ℝ} (published : Maffucci15 → VarianceBound V)
    (h : CapBound Form.round) : VarianceBound V :=
  published (maffucci_premise (bourgain_rudnick h))

end BeyondBox.SphereCaps
