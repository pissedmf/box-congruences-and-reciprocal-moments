module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Union

/-!
# Uniform estimates for binary forms and support of twist families
-/

@[expose] public section

noncomputable section

open Finset Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistKummer


/-- All but a subpower exceptional family are covered by fixed specializations.
The index type can encode odd maps, signs and degree restrictions. -/
def Supported {D T : Type*} (R : ℝ → Finset D) (images : T → ℝ → Finset D) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ S : Finset T,
    (fun X : ℝ ↦ ((R X \ S.biUnion (fun t ↦ images t X)).card : ℝ)) =O[atTop]
      fun X ↦ X ^ ξ

/-- Shell estimate uniform in the real threshold and lower height.
Elements of V index primitive vectors away from the zero divisor. -/
def ShellBound {V : Type*} (height weight : V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ H Y : ℝ, 1 ≤ H → 1 ≤ Y → ∀ S : Finset V,
      (∀ v ∈ S, H ≤ height v ∧ height v < 2*H ∧ Y ≤ weight v) →
      (S.card : ℝ) ≤ C * H ^ ε * (1 + H^2 / Y)

/-- Estimate for a full box, uniform in the square-part threshold. -/
def BoxBound {V : Type*} (height weight : V → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ H Y : ℝ, 1 ≤ H → 1 ≤ Y → ∀ S : Finset V,
      (∀ v ∈ S, height v ≤ H ∧ Y ≤ weight v) →
      (S.card : ℝ) ≤ C * H ^ ε * (1 + H^2 / Y)

/-- Power saving above T^(1+ξ) for |sf(F)| ≤ T^n. -/
def HighTail {V : Type*} (n : ℕ) (height twist : V → ℝ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ η : ℝ, 0 < η ∧
    ∀ S : ℝ → Finset V, (∀ᶠ T in atTop,
      ∀ v ∈ S T, twist v ≤ T^n ∧ T^(1+ξ) < height v) →
      (fun T ↦ ((S T).card : ℝ)) =O[atTop] fun T ↦ T ^ (2-η)

end BeyondBox.TwistKummer
