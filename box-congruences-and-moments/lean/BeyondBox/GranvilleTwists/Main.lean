module

public import BeyondBox.GranvilleTwists.Crossing
public import BeyondBox.GranvilleTwists.Big
public import BeyondBox.GranvilleTwists.Explicit
public import BeyondBox.GranvilleTwists.GraphIff
public import BeyondBox.GranvilleTwists.HaarPlaces
public import BeyondBox.GranvilleTwists.FieldLabels
public import BeyondBox.GranvilleTwists.Synthesis
public import BeyondBox.GranvilleTwists.ProjectiveCount

/-!
# Distinct quadratic twists and new quadratic points

* `granville_integral` and `granville_rational` give the two positive
  main terms with a power saving, Haar factors and symmetry divisors.
* `CurvePoints.new_without_pencil` and `CurvePoints.new_with_pencil`
  concern quadratic fields ordered by absolute discriminant.
* `modular_cases` transfers the latter result to points of orders
  13, 16 and 18 on elliptic curves.

Besides the Vojta input, the hypotheses record geometric realizations,
height comparisons, the uniform plane estimate, translated
lattice estimates and, in the last result, the modular interpretation.
-/
