module

public import BeyondBox.Sparse.Progressions
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The energy and complete-moment inputs for the progression shift
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

open scoped Pointwise

/-- The small-doubling energy estimate at a prescribed exponent. -/
def Energy (K ε : ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)),
    S.Nonempty → ((S + S).card : ℝ) ≤ K * S.card →
    (S.mulEnergy S : ℝ) ≤ B * (S.card : ℝ)^ε *
      ((S.card : ℝ)^2 + (S.card : ℝ)^4 / p)

variable {p : ℕ}

/-- Translated short interval sum. -/
def short (χ : DirichletCharacter ℂ p) (U : ℕ) (x : ZMod p) : ℝ :=
  ‖∑ u ∈ Icc 1 U, χ (x + (u : ZMod p))‖

/-- Theorem A in E. Trevino, arXiv:1412.3062, with inessential constants suppressed. -/
def CompleteMoment : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p), χ ≠ 1 →
    ∀ U : ℕ, k ≤ U →
      ∑ x : ZMod p, short χ U x ^ (2 * k) ≤ C *
        ((p : ℝ) * (U : ℝ)^k + (p : ℝ)^(1/2 : ℝ) * (U : ℝ)^(2*k))

theorem norm_sum (χ : DirichletCharacter ℂ p) (A : Finset (ZMod p)) :
    ‖∑ a ∈ A, χ a‖ ≤ (A.card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := A) (fun a _ => χ.norm_le_one a)

end BeyondBox.ProgressionShift
