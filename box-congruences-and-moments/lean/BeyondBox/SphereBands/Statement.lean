module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform counts on finite subsets of bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

/-- The single-band estimate with constants independent of direction, centre,
radius and half-width. It is stated for arbitrary finite families. -/
def OneBand (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (R H a : ℝ) (v : Fin d → ℝ) (A : Finset (Fin d → ℤ)),
    2 ≤ R → 0 ≤ H → (∑ i, v i ^ 2) = 1 →
    (∀ x ∈ A, (∑ i, (x i : ℝ)^2) = R^2 ∧
      |(∑ i, v i * (x i : ℝ)) - a| ≤ H) →
    (A.card : ℝ) ≤ C * (1 + H) * R ^ ((d : ℝ) - 3 + ε)

end BeyondBox.SphereBands
