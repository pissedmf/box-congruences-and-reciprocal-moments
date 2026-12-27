module

public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Selecting the logarithmic differential factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Module Submodule

abbrev Slot (s : ℕ) := Fin s × Bool

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {s : ℕ}

/-- Extract an independent spanning subfamily, keeping the lower bound coming
from the dominant projection. The ambient space need not be finite dimensional. -/
theorem select_generators {u : Fin s → W} (hu : LinearIndependent K u)
    (v : Slot s → W) (h : ∀ i, u i ∈ span K (Set.range v)) :
    ∃ e : ℕ, s ≤ e ∧ ∃ a : Fin e → Slot s, Function.Injective a ∧
      LinearIndependent K (v ∘ a) ∧ span K (Set.range (v ∘ a)) = span K (Set.range v) := by
  obtain ⟨ι, b, hb, he, hi⟩ := exists_linearIndependent' K v
  let : Fintype ι := Fintype.ofInjective b hb
  have hsub : span K (Set.range u) ≤ span K (Set.range (v ∘ b)) := by
    rw [he, span_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  have : Module.Finite K (span K (Set.range (v ∘ b))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hcard := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hu, Fintype.card_fin, finrank_span_eq_card hi] at hcard
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hcard, b ∘ e, hb.comp e.injective, hi.comp e e.injective, ?_⟩
  rw [← Function.comp_assoc, e.surjective.range_comp, he]

end BeyondBox.SquareAlgebra
