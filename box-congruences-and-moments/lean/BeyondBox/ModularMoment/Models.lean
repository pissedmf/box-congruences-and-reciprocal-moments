module

public import BeyondBox.ModularMoment.Small
public import BeyondBox.ModularMoment.Progression
public import BeyondBox.MomentGeometry.Models

/-!
# Exact moments and uniform examples from the realized comparison models
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.MomentGeometry
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {t : ℕ} {k : Fin t → ℕ} {ε C₀ : ℝ} {pairs : Datum → Prop}

/-- The large-range deformation does not enter this corollary. -/
theorem exact_from_models (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (geom : GenericInput k) (V : Truncated pairs) (models : SmallModels pairs k C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (R : Type*) [CommRing R] [IsDomain R] [CharZero R],
      MappingIncidences R → ∀ A : Finset R, A.Nonempty →
      ((A+A).card:ℝ) ≤ C₀ * A.card → ∀ (w : A → ℂ) (s : ℕ),
      ∃ J : ℝ, matching k (fun x : A => (x:R)) w s = (J:ℂ) ∧ 0 ≤ J ∧
        J ≤ L * (A.card:ℝ)^ε * (A.card:ℝ)^(s - ∑ j, k j) * twoNorm univ w ^ (2*s) :=
  exact_moment he hk ht geom (SmallModels.input hk ht V models)

/-- Simultaneous examples from Section 9, for one outer constant
independent of every width, generator and shift. -/
theorem examples_from_models (ι : Type*) [Fintype ι] [DecidableEq ι] (he : 0 < ε)
    (g₂ : GenericInput quadratic) (g₃ : GenericInput sparse)
    (V : Truncated pairs) (m₂ : SmallModels pairs quadratic (2^Fintype.card ι))
    (m₃ : SmallModels pairs sparse (2^Fintype.card ι)) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (R : Type*) [CommRing R] [IsDomain R] [CharZero R],
      MappingIncidences R → ∀ (h : Widths ι) (a : (ι → ℤ) →+ R) (b : R),
      let A := h.grid.image (fun x => a x + b)
      (A.card^3 ≤ (solutions quadratic A 3).card ∧
        ((solutions quadratic A 3).card:ℝ) ≤ L * (A.card:ℝ)^ε * (A.card:ℝ)^3) ∧
      (A.card^11 ≤ (solutions sparse A 11).card ∧
        ((solutions sparse A 11).card:ℝ) ≤ L * (A.card:ℝ)^ε * (A.card:ℝ)^11) := by
  have h₂ : ∀ j, 0 < quadratic j := by decide
  have h₃ : ∀ j, 0 < sparse j := by decide
  obtain ⟨L,hL,H⟩ := small_estimate he h₂ (by decide) g₂
    (SmallModels.input h₂ (by decide) V m₂)
  obtain ⟨D,_,G⟩ := small_estimate he h₃ (by decide) g₃
    (SmallModels.input h₃ (by decide) V m₃)
  refine ⟨max L D,hL.trans (le_max_left _ _),?_⟩
  intro R _ _ _ v h a b A
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := progression_examples v H G h a b
  refine ⟨⟨h₁,h₂.trans ?_⟩,⟨h₃,h₄.trans ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (by positivity)

end BeyondBox.ModularMoment
