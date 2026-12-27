module

public import BeyondBox.SphereRestriction.Openness
public import BeyondBox.SphereRestriction.Geometry
public import BeyondBox.SphereRestriction.Reparam
public import BeyondBox.SphereBands.Linear
public import BeyondBox.SphereBands.Heights

/-!
# Polynomial and restriction corollaries under the geometric inputs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open SphereBands SphereCaps

variable {b d : ℕ}

/-- Uniform polynomial measurements, with the height and uniform curve inputs
and fixed resolution presentations. -/
theorem polynomial_band (v : EmptyBoundaryV) (hc : ComplexCurveBound)
    (hb : 1 ≤ b) (geom : MorseResolutions b)
    {S : Set (Coeff b)} (hs : IsCompact S) (hm : ∀ c ∈ S, Morse c) :
    PolynomialBand S := by
  obtain ⟨T, ht, hmt, hmargin⟩ := morse_margin hs hm
  exact polynomialBand_of_full (full_of_height hc (bounded_monomialMap hb) hmargin
    (height_comparison rfl le_rfl v (geom.normalized hb ht hmt)))

/-- Common input to the analytic corollaries. The three-dimensional geometric
data suffice for every dimension in the segment estimate. -/
structure SphericalInputs : Prop where
  empty : EmptyBoundaryV
  curve : ComplexCurveBound
  linear : ResolutionFamily (coordinate 3) (chartDomain 1 3 1)

theorem SphericalInputs.segment (I : SphericalInputs) (hd : 3 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
      (p w : Fin d → ℝ), 2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      (∑ j, (w j)^2 = 1) →
      Real.sqrt (∫ s in (0:ℝ)..1, ‖toral A c (wrap (fun j => p j + s * w j))‖ ^ 2) ≤
        C * R ^ (((d:ℝ)-3)/2 + ε) * haarNorm (toral A c) :=
  torus_segment (one_band_of_height I.curve (height_comparison rfl le_rfl I.empty I.linear) hd) he

theorem SphericalInputs.regular (I : SphericalInputs) {ε T : ℝ} {σ : ℝ → ℝ}
    {γ : ℝ → UnitAddTorus (Fin 3)} (he : 0 < ε) (hT : 0 ≤ T)
    (hg : RegularArc γ σ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      2 ≤ R → (∀ n ∈ A, ∑ j, (n j : ℝ)^2 = R^2) →
      Real.sqrt (∫ s in (0:ℝ)..T, ‖toral A c (γ s)‖ ^ 2 * σ s) ≤
        C * R ^ ((1:ℝ)/4 + ε) * haarNorm (toral A c) :=
  torus_regular (one_band_of_height I.curve (height_comparison rfl le_rfl I.empty I.linear) le_rfl) he hT hg

end BeyondBox.SphereRestriction
