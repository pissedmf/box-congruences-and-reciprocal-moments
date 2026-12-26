module

public import BeyondBox.Joint.Infinity
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Removing the auxiliary summand by a full minor
-/

@[expose] public section

noncomputable section

open Module MeasureTheory Matrix
open scoped Classical

namespace BeyondBox.Joint

variable {I J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] {h : Widths D} {U : Submodule ℝ (Space D)}
  [IsZLattice ℝ (h.lattice U)]

variable {W : Type*} [Fintype W]

theorem select {A : Matrix W J ℚ} (ha : LinearIndependent ℚ A.col) :
    ∃ f : J ↪ W, (A.submatrix f id).det ≠ 0 := by
  obtain ⟨κ,g,hg,hspan,hi⟩ := exists_linearIndependent' ℚ A.row
  let _ : Fintype κ := Fintype.ofInjective g hg
  have h : Fintype.card J = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ha,
      linearIndependent_iff_card_eq_finrank_span.mp hi,Set.finrank,Set.finrank,hspan,
      finrank_span_range_row,finrank_span_range_col]
  let e := Fintype.equivOfCardEq h
  let f : J ↪ W := ⟨g ∘ e,hg.comp e.injective⟩
  have hr : LinearIndependent ℚ (A.submatrix f id).row := hi.comp e e.injective
  exact ⟨f,((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hr)).ne_zero⟩

theorem aux_minor (A : Matrix W J ℤ)
    (ha : LinearIndependent ℚ (A.map (Int.castRingHom ℚ)).col) :
    ∃ f : J ↪ W, (A.submatrix f id).det ≠ 0 := by
  obtain ⟨f,hf⟩ := select ha
  refine ⟨f,fun he => hf ?_⟩
  change ((Int.castRingHom ℚ).mapMatrix (A.submatrix f id)).det = 0
  rw [← RingHom.map_det,he,map_zero]

omit [DecidableEq I] in
theorem basis (B : Basis I ℤ (h.lattice U)) : Nonempty (OrthonormalBasis I ℝ U) := by
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin (finrank ℝ U)) = Fintype.card I by
    rw [Fintype.card_fin]
    exact finrank_eq_card_basis (B.ofZLatticeBasis ℝ _))
  exact ⟨(stdOrthonormalBasis ℝ U).reindex e⟩

end BeyondBox.Joint
