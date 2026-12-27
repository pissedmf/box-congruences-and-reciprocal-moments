module

public import BeyondBox.ModularMoment.Theorem
public import BeyondBox.MomentGeometry.Small

/-!
# The characteristic-zero corollary from the small-range comparison
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.MomentGeometry
open scoped Classical

namespace BeyondBox.ModularMoment

open scoped Pointwise

variable {t : ℕ} {k : Fin t → ℕ} {ε C₀ : ℝ}

/-- The restricted theorem uses only the small-range arithmetic comparison. -/
theorem small_estimate (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (geom : GenericInput k) (small : SmallInput k C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ Estimate k (short k) ε C₀ L :=
  weighted he (show Packing k (short k) ε C₀ from
    counts k _ he geom (small_regular he hk ht small))

/-- C01, Section 9. The bound is uniform in both the order and the domain. -/
theorem exact_moment (he : 0 < ε) (hk : ∀ j, 0 < k j) (ht : 0 < t)
    (geom : GenericInput k) (small : SmallInput k C₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (R : Type*) [CommRing R] [IsDomain R] [CharZero R],
      MappingIncidences R → ∀ A : Finset R, A.Nonempty →
      ((A+A).card:ℝ) ≤ C₀ * A.card → ∀ (w : A → ℂ) (s : ℕ),
      ∃ J : ℝ, matching k (fun x : A => (x:R)) w s = (J:ℂ) ∧ 0 ≤ J ∧
        J ≤ L * (A.card:ℝ)^ε * (A.card:ℝ)^(s - ∑ j, k j) * twoNorm univ w ^ (2*s) :=
  characteristic_zero k he geom (small_regular he hk ht small)

end BeyondBox.ModularMoment
