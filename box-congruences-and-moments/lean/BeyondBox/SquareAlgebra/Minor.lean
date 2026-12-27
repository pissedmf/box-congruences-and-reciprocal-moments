module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A nonzero square evaluation minor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Matrix Module Submodule

/-- Independence of finitely many functions is detected by finitely many
evaluation points even when the domain is infinite. -/
theorem nonzero_minor {K α : Type*} [Field K] {e : ℕ}
    {f : Fin e → α → K} (h : LinearIndependent K f) :
    ∃ d : Fin e → α, (Matrix.of (fun i j => f i (d j))).det ≠ 0 := by
  let v (x : α) (i : Fin e) := f i x
  obtain ⟨ι, b, _, he, hi⟩ := exists_linearIndependent' K v
  let : Finite ι := hi.finite
  let : Fintype ι := Fintype.ofFinite ι
  have h₀ : LinearIndependent K (fun i j => f i (b j)) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    apply Fintype.linearIndependent_iff.mp h a _ i
    funext x
    have hx : v x ∈ span K (Set.range (v ∘ b)) := by
      rw [he]
      exact subset_span (Set.mem_range_self x)
    have h' (z) (hz : z ∈ span K (Set.range (v ∘ b))) : a ⬝ᵥ z = 0 := by
      induction hz using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        simpa [dotProduct, v] using congrFun ha j
      | zero => exact dotProduct_zero _
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
    simpa [dotProduct, v] using h' _ hx
  have hc : Fintype.card (Fin e) = Fintype.card ι := by
    apply le_antisymm
    · simpa only [finrank_pi] using h₀.fintype_card_le_finrank
    · simpa only [finrank_pi] using hi.fintype_card_le_finrank
  let u := Fintype.equivOfCardEq hc
  refine ⟨b ∘ u, ?_⟩
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  exact hi.comp u u.injective

end BeyondBox.SquareAlgebra
