module

public import BeyondBox.ModularMoment.Law
public import BeyondBox.ModularMoment.Period

/-!
# Pair correlation from the single-residue moment
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Limit

variable {α s : ℝ}

/-- The original normalized version of Proposition 3. -/
theorem heath_brown (h : CenteredSixth) (hi : Irrational α)
    (ht : exponent α = (2:ℝ)) (hs : 0 ≤ s) :
    Tendsto (statistic α s) atTop (𝓝 s) :=
  pair_correlation h.input hi ht.le hs

end BeyondBox.ModularMoment.Pair
