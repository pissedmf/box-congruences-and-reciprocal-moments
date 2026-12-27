module

public import BeyondBox.PlaneEstimate.Application
public import BeyondBox.PlaneGlobal.Main
public import BeyondBox.PlaneDeformation.Main

/-!
# Joint plane and expansion theorems
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate

variable {pairs : BoxMoments.Geometry.FixedPair → Prop}

/-- Uniform plane bound from the fixed-pair inequalities, the deformation
and curve data, the projective resultant and the proper coset theorem. -/
theorem area
    (hA : Additive) (hG : PlaneGlobal.Geometry) (hr : CurveValuation.ResultantInput)
    (hD : ∀ r d : ℕ, 0 < d → PlaneDeformation.Geometry pairs (Rank r) d)
    (hv : ∀ Y, pairs Y → Y.inequality) : PlaneInput :=
  plane_input hA fun r d hd =>
    PlaneDeformation.strict (hD r d hd) hv hd (PlaneGlobal.exclude hG hr hd)

/-- Uniform expansion with the same geometric and published inputs. -/
theorem full_expansion
    (hA : Additive) (hG : PlaneGlobal.Geometry) (hr : CurveValuation.ResultantInput)
    (hD : ∀ r d : ℕ, 0 < d → PlaneDeformation.Geometry pairs (Rank r) d)
    (hv : ∀ Y, pairs Y → Y.inequality)
    (d k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p m n : ℕ) [Fact p.Prime], 2 ≤ m →
      ∀ (F : MvPolynomial (Fin m) (ZMod p)) (S : Fin m → Finset (ZMod p)),
      F.totalDegree ≤ d → ¬ OneForm (MvPolynomial.map (up p) F) →
      (∀ i, (S i).card = n) → (∀ i, Small (S i) k) →
      c * (n:ℝ)^(-ε) * min ((n:ℝ)^2) p ≤ ((values S F).card : ℝ) :=
  expansion_of_plane (area hA hG hr hD hv) d k hε

end BeyondBox.PlaneEstimate
