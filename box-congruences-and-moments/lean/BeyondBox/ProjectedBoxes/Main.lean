module

public import BeyondBox.ProjectedBoxes.Visible
public import BeyondBox.ProjectedBoxes.Shift
public import BeyondBox.ProjectedBoxes.Curve
public import BeyondBox.ProjectedBoxes.Degrees
public import BoxMoments.Counting.Endpoint

/-!
# Projected boxes and visibility
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open BoxMoments

/-- The required product hypothesis follows from the existing strict-range
package for the three degrees, with the fixed divisor allowed length one. -/
theorem box_input (h : Leading.StrictRanges ![2,1,1]) :
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧ Boxes δ A := by
  intro δ hδ
  have hd : ∀ i : Fin 3, 0 < (![2,1,1] : Fin 3 → ℕ) i := by decide
  obtain ⟨A,hA⟩ := Leading.tiled_endpoint hd h (C := 1) le_rfl hδ
  exact ⟨A,hA.nonneg,products_of_leading hd hA⟩

end BeyondBox.ProjectedBoxes
