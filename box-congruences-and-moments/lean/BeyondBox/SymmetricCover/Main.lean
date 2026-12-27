module

public import BeyondBox.SymmetricCover.Deck
public import BeyondBox.SymmetricCover.Ramification
public import BeyondBox.SymmetricCover.Splitting
public import BeyondBox.SymmetricCover.Endpoint
public import BeyondBox.SymmetricCover.DyadicPoint
public import BeyondBox.SymmetricCover.BranchNull
public import BeyondBox.SymmetricCover.Restore

/-!
# The explicit symmetric-group specialization and its coefficient
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

/-- The interval evaluations are external numerical inputs. The polynomial
cancellations, Euler product tail and interval arithmetic are exact. -/
theorem cStar_radius (hv : realValue ∈ realInterval)
    (hj : finiteAdjusted * restoration acceleration ∈ adjustedInterval) :
    |cStar - 22.14908224417917| < 9 / (10 : ℝ) ^ 15 := by
  rw [cStar_eq]
  exact radius_claim (interval_of_acceleration hv hj)

end BeyondBox.SymmetricCover
