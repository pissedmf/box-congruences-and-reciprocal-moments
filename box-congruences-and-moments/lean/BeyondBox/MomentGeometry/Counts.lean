module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Two uniform counts for a partition by coordinate subsets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry

/-- For each class, control both the omitted variables with the retained
ones fixed, and the retained variables at a fixed value of the sum with
the omitted ones fixed. -/
structure Counts {ι A τ : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    (pick : (ι → A) → Finset ι) (F : (ι → A) → τ) (B C : ℝ) : Prop where
  completion : ∀ (I : Finset ι) (y : I → A),
    ((univ.filter (fun x => pick x = I ∧ (fun i : I => x i) = y)).card : ℝ) ≤ C
  fibre : ∀ (I : Finset ι) (z : ↥(Iᶜ) → A) (ν : τ),
    ((univ.filter (fun x => pick x = I ∧ (fun i : ↥(Iᶜ) => x i) = z ∧ F x = ν)).card : ℝ) ≤ B

end BeyondBox.MomentGeometry
