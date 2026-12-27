module

public import BeyondBox.SphereBands.Linear
public import BeyondBox.SphereBands.PrincipalData
public import BeyondBox.SphereBands.EqualJac
public import BeyondBox.SphereBands.UniformBand
public import BeyondBox.SphereBands.Path
public import BeyondBox.SphereBands.TwoBands

/-!
# Spherical bands from the geometric presentation and the curve input
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.SphereCaps
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k : ℕ} {ν : ℝ}

/-- Reduction on a d-dimensional sphere to one proper hypersurface section.
The chart family only needs to cover the transverse range. -/
theorem transverse_support (v : EmptyBoundaryV) (hd : d = k+2)
    (hk : 1 ≤ k) (hν : 0 < ν)
    (geom : ResolutionFamily (coordinate d) (chartDomain k d ν)) :
    NarrowSupport (coordinate d) (transverse k d ν) :=
  linear_support hk hν (height_comparison hd hk v geom)

/-- The one-band theorem in every dimension at least three. Only the
three-dimensional, single-normal resolutions are needed. -/
theorem one_band (v : EmptyBoundaryV) (hc : ComplexCurveBound)
    (geom : ResolutionFamily (coordinate 3) (chartDomain 1 3 1)) (hd : 3 ≤ d) :
    OneBand d :=
  one_band_of_height hc (height_comparison rfl le_rfl v geom) hd

theorem one_band_upstream (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality)
    (hc : ComplexCurveBound) (geom : ResolutionFamily (coordinate 3) (chartDomain 1 3 1))
    (hd : 3 ≤ d) : OneBand d := one_band (empty_of_upstream v) hc geom hd

/-- A version with multiplicative metric coordinates, before the
critical changes of chart and the subtraction of projected rows. -/
theorem one_band_of_principal (v : EmptyBoundaryV) (hc : ComplexCurveBound)
    (geom : PrincipalFamily (coordinate 3) (chartDomain 1 3 1)) (hd : 3 ≤ d) :
    OneBand d := one_band v hc geom.toResolution hd

/-- In the upstream formulation the only additional inputs are a
uniform curve estimate and the geometric construction for the family of
three-dimensional incidence varieties. -/
theorem one_band_of_principal_upstream
    (v : OAI.NumberTheory.Vojta.TruncatedHeightInequality) (hc : ComplexCurveBound)
    (geom : PrincipalFamily (coordinate 3) (chartDomain 1 3 1)) (hd : 3 ≤ d) :
    OneBand d := one_band_of_principal (empty_of_upstream v) hc geom hd

end BeyondBox.SphereBands
