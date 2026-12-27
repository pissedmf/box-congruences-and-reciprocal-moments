module

public import BeyondBox.TwistLong.Minima

/-!
# The long-range one-root discrepancy interface
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistAsymptotic BeyondBox.TwistLong
open scoped Classical

namespace BeyondBox.TwistMinimum

def Planar (A B : ℤ) : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ X : ℝ in atTop,
    ∀ (u : ℕ) (r : Root), IsRoot A B u r → (u:ℝ) ≤ X → ∀ U : ℝ, 0 < U → U ≤ X →
      ∀ S : Finset Vec, (∀ v, v ∈ S ↔ RealBox A B η U v ∧ Span u r v) →
        |(S.card:ℝ) - U^2 * volume.real (realWindow (realQ A B) η) / (u:ℝ)^2 *
          primFactor u| ≤ X^(lossExp η) * (1+U/lam u r)

end BeyondBox.TwistMinimum
