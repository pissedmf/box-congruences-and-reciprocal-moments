module

public import BeyondBox.ApproxPath.Construction
public import BeyondBox.MultiplierMoment.Variance

/-!
# Selected coefficients in Beyond Box Congruences, lines 1599–1619
-/

@[expose] public section

namespace BeyondBox.ApproxPath

/-- The simultaneous full-dimensional construction and explicit selected member. -/
theorem all_approximants (b : Ceiling) : Construction b :=
  construction_of_variance MultiplierMoment.varBound b

/-- The simultaneous four-digit construction through exponent 5/4. -/
theorem four_digits : FourDigits :=
  four_of_variance MultiplierMoment.varBound

end BeyondBox.ApproxPath
