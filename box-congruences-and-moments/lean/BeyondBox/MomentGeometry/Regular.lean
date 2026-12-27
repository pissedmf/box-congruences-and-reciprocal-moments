module

public import BeyondBox.MomentGeometry.Motion
public import BeyondBox.MomentGeometry.Counts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# The regular fibres needed from the arithmetic comparison
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry

open scoped Pointwise

variable {t : ℕ} {p : ℕ} [Fact p.Prime]

abbrev Closure (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

def liftPoint {A : Finset (ZMod p)} (x : A) : Closure p :=
  algebraMap (ZMod p) (Closure p) x.val

theorem liftPoint_injective (A : Finset (ZMod p)) :
    Function.Injective (liftPoint (A := A)) :=
  (algebraMap (ZMod p) (Closure p)).injective.comp Subtype.val_injective

/-- The loss attached to the successive degrees at size N. -/
def cost (k : Fin t → ℕ) (N p : ℕ) :=
  ∏ j, max 1 ((N : ℝ) ^ k j / p)

theorem cost_one (k : Fin t → ℕ) (N p : ℕ) : 1 ≤ cost k N p := by
  unfold cost
  generalize (univ : Finset (Fin t)) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj]
    exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih

/-- A single uniform cutoff and front factor for a fixed index type,
with an optional size restriction on the field. -/
def Restricted (ι : Type) [Fintype ι] (k : Fin t → ℕ)
    (admissible : ℕ → ℕ → Prop) (ε C₀ : ℝ) : Prop :=
  ∃ (a : ℕ) (D : ℝ), 1 ≤ D ∧
    ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)), A.Nonempty →
      ((A + A).card : ℝ) ≤ C₀ * A.card → admissible A.card p →
      ∀ (ν : Fin t → ZMod p) (E : Finset (ι → A)),
        (∀ y ∈ E, (fun j => ∑ i, (y i : ZMod p) ^ k j) = ν) →
        (∀ y ∈ E, ¬ Motion k a univ (liftPoint ∘ y)) →
        (E.card : ℝ) ≤ D * (A.card : ℝ) ^ ε * cost k A.card p

/-- Only nonempty index sets require the arithmetic theorem. -/
def RegularInput (k : Fin t → ℕ) (admissible : ℕ → ℕ → Prop) (ε C₀ : ℝ) :=
  ∀ I : Finset (Fin (∑ j, k j)), I.Nonempty → Restricted I k admissible ε C₀

end BeyondBox.MomentGeometry
