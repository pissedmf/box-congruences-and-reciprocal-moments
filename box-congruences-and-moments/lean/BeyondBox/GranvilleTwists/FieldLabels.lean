module

public import BeyondBox.GranvilleTwists.Quadratic
public import BeyondBox.GranvilleTwists.Pencil
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

/-!
# The absolute field discriminant agrees with the label cutoff
-/

@[expose] public section

noncomputable section

open NumberField
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsQuadraticExtension ℚ K]
  {d : ℤ}

/-- The label of a field determines its absolute discriminant. -/
theorem field_discrim (hd : Squarefree d) (e : K ≃ₐ[ℚ] Quad d) :
    (discr K).natAbs = discrim d := by
  obtain ⟨b,⟨hb,-,⟨g⟩,he⟩,-⟩ := quadratic_label K
  have h := (labels_unique hb hd).mp ⟨g.symm.trans e⟩
  rwa [← h]

theorem model_discrim (hd : Squarefree d) (hne : d ≠ 1) :
    let _ := nonsplit hd hne
    (discr (Quad d)).natAbs = discrim d := by
  let _ := nonsplit hd hne
  exact field_discrim (K := Quad d) hd AlgEquiv.refl

/-- Thus the absolute discriminant test on a labelled field agrees
pointwise with the test used in `fields`. -/
theorem field_cutoff (hd : Squarefree d) (e : K ≃ₐ[ℚ] Quad d) (X : ℝ) :
    boundedBy X d ↔ ((discr K).natAbs:ℝ) ≤ X := by
  rw [field_discrim hd e]
  rfl

end BeyondBox.GranvilleTwists
