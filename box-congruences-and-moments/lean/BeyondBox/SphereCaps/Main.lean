module

public import BeyondBox.SphereCaps.Charts
public import BeyondBox.SphereCaps.Ratio
public import BeyondBox.SphereCaps.Combine
public import BeyondBox.SphereCaps.Resolution
public import BeyondBox.SphereCaps.Maffucci
public import BeyondBox.SphereCaps.Residue
public import BeyondBox.SphereCaps.Critical

/-!
# Lattice points in spherical caps from a height inequality
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Geometry OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.SphereCaps

theorem difference_of_data {Q : Form} (v : TruncatedHeightInequality) (d : DiagonalData Q) :
    DifferenceBound Q := by
  apply difference _ d.models
  apply (FixedPair.truncated_iff EmptyPair).mpr
  exact fun Y hY => BoxMoments.Vojta.fixed_pairs v Y hY.1

theorem cubes_of_data {Q : Form} (v : TruncatedHeightInequality) (b : CurveBound)
    (d : DiagonalData Q) : CubeBound Q :=
  cubes_of_difference (difference_of_data v d) b

theorem caps_of_data {Q : Form} (v : TruncatedHeightInequality) (b : CurveBound)
    (d : DiagonalData Q) : CapBound Q :=
  (cubes_of_data v b d).cap

/-- The literal C05 cap bound, with the zero-denominator convention at
nonrational centres. Only the form and exponent precede the constant. -/
theorem spherical_caps (Q : Form) (v : TruncatedHeightInequality) (b : CurveBound)
    (d : DiagonalData Q) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : Vec ℝ) (R : ℝ) (z : Vec ℝ) (r : ℝ),
      0 < R → 0 ≤ r →
      ((cap Q c R z r).ncard : ℝ) ≤ A * (1+r)^ε * (1+r^2/(den c*R)) :=
  cap_count (caps_of_data v b d) ε hε

theorem round_corollaries (v : TruncatedHeightInequality) (b : CurveBound)
    (d : DiagonalData Form.round) :
    BourgainRudnick ∧ Maffucci15 := by
  have hc := cubes_of_data v b d
  have hb := bourgain_rudnick hc.cap
  exact ⟨hb,maffucci_premise hb⟩

end BeyondBox.SphereCaps
