module

public import BeyondBox.BilliardLaw.Predictions
public import BeyondBox.BilliardLaw.Overlap
public import BeyondBox.BilliardLaw.Ford
public import BeyondBox.BilliardLaw.Harmonic

/-!
# A metric lower envelope for the rectangular billiard
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open BeyondBox.DoublePell
open BeyondBox.Pairs.PrimeBins

variable (ford : FordUpper) (mt : Mertens) (walk : ∃ A, BeyondBox.BilliardTable.StrictBallot A)

include ford mt walk

/-- At the same scales, both sides of the table cardinality estimate and the
full family of arithmetic prefixes, including the coprime lower bound. -/
theorem billiard_table_cardinality :
    ∃ T K U : ℝ, 1 ≤ T ∧ 1 ≤ K ∧ 0 < U ∧ ∀ ε : ℝ, 0 < ε →
      ∃ ξ R d : ℝ, 0 < ξ ∧ ξ ≤ ε ∧ 0 < R ∧ 0 < d ∧
        ∀ᶠ i in atTop, ∃ t : Table i T K R ξ d,
          √d * (X i * density i) ≤ (t.B.card : ℝ) ∧
          (t.B.card : ℝ) ≤ U * (X i * density i) := by
  obtain ⟨T,K,hT,hK,h⟩ := BeyondBox.BilliardTable.tables_of_strict mt walk
  obtain ⟨U,hU,h'⟩ := balanced_upper ford
  refine ⟨T,K,U,hT,hK,hU,?_⟩
  intro ε hε
  obtain ⟨ξ,R,d,hξ,hξ',hR,hd,hh⟩ := h ε hε
  refine ⟨ξ,R,d,hξ,hξ',hR,hd,?_⟩
  filter_upwards [hh,h'] with i hi hu
  obtain ⟨t⟩ := hi
  exact ⟨t,BeyondBox.BilliardTable.size_lower t hd.le,hu t.B t.balanced⟩

/-- The criterion and both quotient limits for each prescribed positive
nonincreasing gauge. -/
theorem billiard_criterion {ψ : ℕ → ℝ} (hψ : Gauge ψ) :
    ∀ᵐ α : ℝ, 0 < α →
      (smallGapIO ψ α ↔ ¬ Summable (fun i => seriesTerm ψ (i+3))) ∧
      (¬ Summable (fun i => seriesTerm ψ (i+3)) → liminf (scaledGap ψ α) atTop = 0) ∧
      (Summable (fun i => seriesTerm ψ (i+3)) → Tendsto (scaledGap ψ α) atTop atTop) :=
  criterion ford (BeyondBox.BilliardTable.tables_of_strict mt walk) hψ

/-- The critical exponent and all smaller powers on one conull set. -/
theorem billiard_iterated_logs :
    ∀ᵐ α : ℝ, 0 < α →
      (∃ᶠ N : ℕ in atTop,
        δ α N ≤ (log (log N)) ^ 2 / (N * (log N) ^ (1 - 2*c))) ∧
      (∀ ε : ℝ, 0 < ε → {N : ℕ | δ α N ≤ threshold ε N}.Finite) :=
  iterated_logs ford (BeyondBox.BilliardTable.tables_of_strict mt walk)

/-- The infinitely-often prediction (13) of Aistleitner, El-Baz and
Munsch, in their first-N-gaps convention. -/
theorem billiard_prediction13 :
    ∀ᵐ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
      ∃ᶠ N : ℕ in atTop, δ α (N+1) ≤ (log N) ^ (2*c + ε) / (N * log N) :=
  prediction13_gaps ford (BeyondBox.BilliardTable.tables_of_strict mt walk)
end BeyondBox.BilliardLaw
