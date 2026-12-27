module

public import Mathlib.Tactic.ComputeDegree
public import BeyondBox.SquareAlgebra.Denominator

/-!
# The scaled and affine integral denominator charts
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

open SquareAlgebra

variable {O : Type*} [CommRing O]

def scaledPoly (d u v : O) : O[X] := scaled (C d) (C u) (C v) X
def affinePoly (d u v : O) : O[X] := affine (C d) (C u) (C v) X

theorem scaledPoly_eq (d u v x : O) :
    (scaledPoly d u v).eval (d*x) = d^2 * (affinePoly d u v).eval x := by
  simp [scaledPoly, scaled, affinePoly, affine]
  ring

theorem scaledPoly_deg [Nontrivial O] (d u v : O) : (scaledPoly d u v).natDegree = 5 := by
  unfold scaledPoly scaled
  compute_degree!

end BeyondBox.Icosahedron
