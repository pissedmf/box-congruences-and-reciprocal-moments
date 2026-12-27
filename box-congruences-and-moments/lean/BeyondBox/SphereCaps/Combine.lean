module

public import BeyondBox.SphereCaps.Caps
public import BeyondBox.SphereCaps.Small
public import BeyondBox.SphereCaps.Rational

/-!
# Cap estimates from the difference and curve estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereCaps

theorem cubes_of_difference {Q : Form} (hd : DifferenceBound Q) (hc : CurveBound) :
    CubeBound Q := of_rational (small_to_rational hd.small hc)

theorem caps_of_difference {Q : Form} (hd : DifferenceBound Q) (hc : CurveBound) :
    CapBound Q := (cubes_of_difference hd hc).cap

end BeyondBox.SphereCaps
