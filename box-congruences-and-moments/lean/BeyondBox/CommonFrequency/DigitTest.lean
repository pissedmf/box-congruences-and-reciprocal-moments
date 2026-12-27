module

public import BeyondBox.MultiplierMoment.Defs

/-!
# Initial rectangles needed at the convergent denominators
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open Filter BeyondBox.MultiplierMoment

/-- A single list for every scale parameter. The second assertion is uniform
on a compact interval of test radii and a fixed range of denominator ratios. -/
def DigitTest (bad : ℕ → Finset ℕ) : Prop :=
  (∀ᶠ q : ℕ in atTop, ((bad q).card : ℝ) ≤ (q : ℝ) ^ (0.805 : ℝ)) ∧
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ q a : ℕ, 0 < q → a < q → a.Coprime q → a ∉ bad q →
      (N : ℝ) ^ (1.551 : ℝ) / 4 ≤ q → (q : ℝ) ≤ 33 * (N : ℝ) ^ (1.551 : ℝ) →
    ∀ t : ℝ, s / 2 ≤ t → t ≤ 2 * s → ∀ x y : ℕ, x ≤ 2 * N → y ≤ 2 * N →
      |(F q a (initial x) (initial y) (initial ⌊t * (q : ℝ) * (N : ℝ) ^ (-1.1 : ℝ)⌋₊) : ℝ) -
        t * (N : ℝ) ^ (-1.1 : ℝ) * x * y| ≤ C * (N : ℝ) ^ (0.89 : ℝ)

end BeyondBox.CommonFrequency
