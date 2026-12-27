module

public import BeyondBox.SphereBands.Normals
public import BeyondBox.SphereBands.Count
public import BeyondBox.SphereBands.Slices

/-!
# The linear measurement in arbitrary dimension
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.SphereCaps
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k : ℕ} {ν : ℝ}

def coordinate (d : ℕ) : Measurement d d := fun _ x i => (x i : ℝ)

theorem bounded_coordinate (d : ℕ) : BoundedMeasurement (coordinate d) :=
  fun _ hR _ hx i => coord_bound hx (zero_le_one.trans hR) i

theorem linear_support (hk : 1 ≤ k) (hν : 0 < ν)
    (h : HeightComparison (coordinate d) (chartDomain k d ν)) :
    NarrowSupport (coordinate d) (transverse k d ν) :=
  narrow_support hk (bounded_coordinate d) (transverse_margin hν) h

theorem dimension_three (hc : ComplexCurveBound)
    (h : HeightComparison (coordinate 3) (chartDomain 1 3 1)) : OneBand 3 := by
  have hs := linear_support le_rfl zero_lt_one h
  rw [← single_transverse] at hs
  have he := full_measurement hc hs
  intro ε hε
  obtain ⟨C, hC, hm⟩ := he ε hε
  refine ⟨C, hC, ?_⟩
  intro R H a v A hR hH hv hA
  simpa only [Nat.cast_ofNat, sub_self, zero_add] using hm R H a v A hR hH hv hA

theorem one_band_of_height (hc : ComplexCurveBound)
    (h : HeightComparison (coordinate 3) (chartDomain 1 3 1)) (hd : 3 ≤ d) :
    OneBand d := (dimension_three hc h).lift hd

end BeyondBox.SphereBands
