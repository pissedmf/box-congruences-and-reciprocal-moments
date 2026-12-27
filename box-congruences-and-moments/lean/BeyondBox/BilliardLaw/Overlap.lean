module

public import BeyondBox.BilliardLaw.Profile
public import BeyondBox.BilliardTable.Main

/-!
# Uniform two-scale event estimates
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory

/-- A choice of tables and constants independent of the entire tolerance
sequence, valid for every pair of sufficiently large scales. -/
theorem billiard_overlap (ford : FordUpper) (mt : BeyondBox.Pairs.PrimeBins.Mertens)
    (walk : ∃ A, BeyondBox.BilliardTable.StrictBallot A) :
    ∃ (B : ℕ → Finset ℕ) (L U W V : ℝ) (I : ℕ),
      0 < L ∧ 0 < U ∧ 0 < W ∧ 0 < V ∧
      ∀ τ : ℕ → ℝ, Tolerances τ → ∀ i ≥ I,
        (∀ n ∈ B i, Balanced i n) ∧
        L * scaleMass τ i ≤ volume.real (success B τ i) ∧
        volume.real (success B τ i) ≤ U * scaleMass τ i ∧
        ∀ j > i,
          volume.real (success B τ i ∩ success B τ j) ≤ W * (scaleMass τ i * τ j) ∧
          (√(X (j-i)) ≤ X (j-i) * τ i →
            volume.real (success B τ i ∩ success B τ j) ≤
              V * (scaleMass τ i * skew i j * scaleMass τ j)) := by
  obtain ⟨B,D,U,V,hD,hU,hV,h⟩ :=
    profiles ford (BeyondBox.BilliardTable.tables_of_strict mt walk)
  obtain ⟨I,hI⟩ := eventually_atTop.mp h
  refine ⟨B,2*D,2*U,2*U*784,2*U*V,I,by positivity,by positivity,
    by positivity,by positivity,?_⟩
  intro τ hτ i hi
  have P := hI i hi
  exact ⟨P.balanced, P.event_lower hτ, P.event_upper hτ, fun j hij =>
    P.overlap_cases (hI j (hi.trans hij.le)) hV hτ hij⟩
end BeyondBox.BilliardLaw
