module

public import BeyondBox.MultiplierMoment.Removal
public import BeyondBox.MultiplierMoment.Direct
public import BeyondBox.MultiplierMoment.Twist
public import BeyondBox.MultiplierMoment.Exceptional

/-!
# Varying the multiplier, synthesis lines 1485–1540
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open Filter

/-- The maximum inside the unit average. Only the shifted initial-sum
estimate enters from outside the finite argument. -/
theorem twisted_maximal (h : TwistInput) : MaxBound :=
  variation_maximal (twist_variation h)

/-- The count of exceptional units at inverse logarithmic relative precision. -/
theorem twisted_exceptions (h : TwistInput) {C ε η : ℝ} (hc : 1 ≤ C) (he : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ q M K : ℕ, 0 < q → q ≤ N^2 → N / C ≤ M →
      (M : ℝ) ≤ C * N → (N : ℝ)^η ≤ K →
      (K ≤ N^4 → ((exceptions q M N K (D q M N K / Real.log N)).card : ℝ) ≤
        (N : ℝ)^ε * (q : ℝ)^2 / ((M : ℝ) * N * K)) ∧
      (N^4 < K → exceptions q M N K (D q M N K / Real.log N) = ∅) :=
  exceptional_units (twisted_maximal h) hc he hη

end BeyondBox.MultiplierMoment
