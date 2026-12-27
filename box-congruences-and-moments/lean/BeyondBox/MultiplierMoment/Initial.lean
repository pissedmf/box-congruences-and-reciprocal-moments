module

public import BeyondBox.MultiplierMoment.Defs

/-!
# Mean and second moment on initial intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open Filter

/-- First moment, including the contribution from nonunits. -/
def BiasBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ q M N K : ℕ, 0 < q → q ≤ X → M ≤ X → N ≤ X → K ≤ X →
      |mean q (initial M) (initial N) (initial K) - D q M N K| ≤
        (X : ℝ) ^ ε * ((M : ℝ) * N + ((M : ℝ) + N + 1) * K) / q

/-- Unconditional variance on initial intervals. -/
def VarBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ q M N K : ℕ, 0 < q → q ≤ X → M ≤ X → N ≤ X → K ≤ X →
      (∑ a ∈ units q, ((F q a (initial M) (initial N) (initial K) : ℝ) -
        mean q (initial M) (initial N) (initial K)) ^ 2) ≤
          (q.totient : ℝ) * (X : ℝ) ^ ε * (D q M N K + (K : ℝ) ^ 2)

end BeyondBox.MultiplierMoment
