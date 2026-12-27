module

public import BeyondBox.TwistRank.Fixed
public import BeyondBox.TwistRank.Examples

/-!
# The sharp laws for fixed curves
-/

@[expose] public section

noncomputable section

open Filter Asymptotics OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistRank

open TwistKummer (truncated)

theorem congruent_ok : congruentCurve.discriminant ≠ 0 := pilot_discriminants.1
theorem second_ok : secondCurve.discriminant ≠ 0 := by rw [pilot_discriminants.2.1]; decide
theorem long_ok : longCurve.discriminant ≠ 0 := pilot_discriminants.2.2.1
theorem reflected_ok : longCurve.inverse.discriminant ≠ 0 := pilot_discriminants.2.2.2

variable {c : ℝ} {pos : Bool}

theorem congruent (D : FixedInputs congruentCurve congruent_ok 1 pos c)
    (v : TruncatedHeightInequality) (hc : 0 < c) :
    Law (min (2*c) (1/3)) (R congruentCurve congruent_ok 2 pos c) :=
  congruent_law (D.data v) (truncated v) hc

theorem second {J : Type*} (D : FixedInputs secondCurve second_ok 1 pos c)
    (G : SquareGeometry J) (hJ : JacobianInput G (modelShape secondCurve 2 pos))
    (v : TruncatedHeightInequality) (hc : 0 < c) :
    Law (min (2*c) (1/4)) (R secondCurve second_ok 2 pos c) :=
  second_law (D.data v) G hJ (truncated v) hc

theorem signed_three (D : FixedInputs longCurve long_ok 2 false c)
    (v : TruncatedHeightInequality) (hc : 1/2 ≤ c) :
    Law (1/4) (R longCurve long_ok 3 false c) :=
  long_signed (D.data v) (truncated v) hc

theorem positive_three (D : FixedInputs longCurve.inverse reflected_ok 2 true c)
    (v : TruncatedHeightInequality) (hc : 1/2 ≤ c) :
    Law (1/4) (R longCurve.inverse reflected_ok 3 true c) :=
  long_positive (D.data v) (truncated v) hc

end BeyondBox.TwistRank
