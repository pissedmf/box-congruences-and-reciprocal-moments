module

public import BeyondBox.Icosahedron.Quintic

/-!
# The four tests for an extra exceptional prime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Icosahedron

/-- The prime and good reduction requirements are imposed separately.
The rightmost two tests are simultaneous divisibilities. -/
def extra (p q : ℕ) (x : ℤ × ℤ × ℤ) : Prop :=
  (p ∣ q ∧ (p : ℤ)^3 ∣ R x.1 x.2.1 x.2.2) ∨
  (¬ p ∣ q ∧ ((p : ℤ)^2 ∣ R x.1 x.2.1 x.2.2 ∨ (p : ℤ)^2 ∣ x.1)) ∨
  ((p : ℤ) ∣ R x.1 x.2.1 x.2.2 ∧ (p : ℤ) ∣ x.1 * J x.1 x.2.1) ∨
  ((p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2.1)

end BeyondBox.SquareTail
