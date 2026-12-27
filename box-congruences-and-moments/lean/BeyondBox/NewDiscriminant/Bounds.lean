module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The fixed-height and product inequalities for new points
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.NewDiscriminant


/-- Absolute logarithmic height compared to the absolute field discriminant. -/
def HeightCutoff {P : Type} (disc : P → ℕ) (h : P → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, h x ≤ C * (1 + Real.log (disc x : ℝ))

/-- The fixed length inequality before dividing by log X and sending X to infinity.
For arbitrary fields use budget s * b. For one common field use 1. -/
def ProductBound (X : ℕ → ℝ) (s r n d N : ℕ) (C₁ α lam μ budget : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop,
    (((s : ℝ) - 1) * lam + (s : ℝ) * ((r : ℝ) / n) * α) * Real.log (X k) ≤
      (budget + 1 + ((d : ℝ) + 1) * C₁ + ((N : ℝ) + 1) * μ) * Real.log (X k) + C

end BeyondBox.NewDiscriminant
