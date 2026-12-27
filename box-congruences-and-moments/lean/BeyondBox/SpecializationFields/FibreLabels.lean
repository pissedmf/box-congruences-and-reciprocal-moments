module

public import BeyondBox.SpecializationFields.Algebras
public import BeyondBox.SpecializationFields.Realization

/-!
# Recovering unmarked field classes from finite étale algebra labels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace FibreAlgebra

def ground : EmbeddedField :=
  ⟨⊥,(IntermediateField.botEquiv ℚ Omega).symm.toLinearEquiv.finiteDimensional⟩

/-- The value on disconnected labels does not enter the field count. -/
def asField (k : Label) : EmbeddedField.Unmarked :=
  if h : connected k then h.choose.classOf else ground.classOf

@[simp] theorem asField_ofField (E : EmbeddedField) :
    asField (ofField E).label = E.classOf := by
  have h : connected (ofField E).label := ⟨E,rfl⟩
  rw [asField,dite_eq_left h]
  exact EmbeddedField.classOf_eq.mpr (label_eq.mp h.choose_spec)

theorem faithful : Set.InjOn asField {k | connected k} := by
  rintro _ ⟨E,rfl⟩ _ ⟨F,rfl⟩ hh
  rw [asField_ofField,asField_ofField] at hh
  exact label_eq.mpr (EmbeddedField.classOf_eq.mp hh)

/-- For field labels this is the absolute discriminant in mathlib. The
discriminant of a product is only used through the local comparison data. -/
def discriminant (d : Label → ℕ) (k : Label) :=
  if connected k then EmbeddedField.classDisc (asField k) else d k

@[simp] theorem discriminant_ofField (d : Label → ℕ) (E : EmbeddedField) :
    discriminant d (ofField E).label = E.absDisc := by
  have h : connected (ofField E).label := ⟨E,rfl⟩
  rw [discriminant,ite_eq_left h,asField_ofField,EmbeddedField.classDisc_classOf]

variable {τ : Type*} {B : ℕ} {d : Label → ℕ} {F : τ → FibreAlgebra}
    {N : Counted (fun t => (F t).label) (discriminant d) B}

/-- A field label is connected exactly when it has a field representative. -/
def realization (N : Counted (fun t => (F t).label) (discriminant d) B)
    (hc : N.connected = connected) : Realization N where
  asField := asField
  faithful := by rw [hc]; exact faithful
  disc k hk := by
    rw [hc] at hk
    exact (ite_eq_left hk).symm

theorem mem_realization (hc : N.connected = connected) (E : EmbeddedField) (X : ℝ) :
    E.classOf ∈ (realization N hc).specializations X ↔
      (E.absDisc : ℝ) ≤ X ∧ ∃ t, Nonempty ((F t).carrier ≃ₐ[ℚ] E.1) := by
  rw [Realization.mem_specializations, EmbeddedField.classDisc_classOf]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨t,ht,he⟩
    rw [hc] at ht
    exact ⟨t,label_eq.mp (faithful ht (show connected (ofField E).label from ⟨E,rfl⟩)
      (he.trans (asField_ofField E).symm))⟩
  rintro ⟨t,h⟩
  have he : (F t).label = (ofField E).label := label_eq.mpr h
  refine ⟨t,?_,?_⟩
  · rw [hc]
    exact ⟨E,he.symm⟩
  change asField (F t).label = _
  rw [he,asField_ofField]

end FibreAlgebra

end BeyondBox.SpecializationFields
