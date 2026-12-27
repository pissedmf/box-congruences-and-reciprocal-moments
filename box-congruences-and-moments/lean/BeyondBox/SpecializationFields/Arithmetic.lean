module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Unmarked number fields and the actual Galois denominator
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

/-- Finite subextensions of a single algebraic closure. -/
abbrev EmbeddedField :=
  {E : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ E}

namespace EmbeddedField

def absDisc (E : EmbeddedField) : ℕ :=
  let : NumberField E.1 := @NumberField.mk _ _ inferInstance E.2
  (NumberField.discr E.1).natAbs

theorem absDisc_pos (E : EmbeddedField) : 0 < E.absDisc := by
  let : NumberField E.1 := @NumberField.mk _ _ inferInstance E.2
  exact Int.natAbs_pos.mpr (NumberField.discr_ne_zero E.1)

theorem absDisc_congr {E L : EmbeddedField} (e : E.1 ≃ₐ[ℚ] L.1) :
    E.absDisc = L.absDisc := by
  let : NumberField E.1 := @NumberField.mk _ _ inferInstance E.2
  let : NumberField L.1 := @NumberField.mk _ _ inferInstance L.2
  exact congrArg Int.natAbs (NumberField.discr_eq_discr_of_algEquiv E.1 e)

/-- Mathlib's Hermite theorem is already stated inside a fixed ambient field. -/
theorem finite_at (X : ℝ) : {E : EmbeddedField | (E.absDisc : ℝ) ≤ X}.Finite := by
  refine (NumberField.finite_of_discr_bdd (AlgebraicClosure ℚ) ⌊X⌋₊).subset ?_
  intro E hE
  let : NumberField E.1 := @NumberField.mk _ _ inferInstance E.2
  change |NumberField.discr E.1| ≤ (⌊X⌋₊ : ℤ)
  rw [← Int.natCast_natAbs]
  exact Nat.cast_le.mpr (Nat.le_floor hE)

def isomorphism : Setoid EmbeddedField where
  r E L := Nonempty (E.1 ≃ₐ[ℚ] L.1)
  iseqv := by
    constructor
    · intro E
      exact ⟨AlgEquiv.refl⟩
    · rintro E L ⟨e⟩
      exact ⟨e.symm⟩
    · rintro E L M ⟨e⟩ ⟨h⟩
      exact ⟨e.trans h⟩

abbrev Unmarked := Quotient isomorphism

def classOf (E : EmbeddedField) : Unmarked := Quotient.mk isomorphism E

theorem classOf_eq {E L : EmbeddedField} :
    E.classOf = L.classOf ↔ Nonempty (E.1 ≃ₐ[ℚ] L.1) :=
  ⟨Quotient.exact,@Quotient.sound _ isomorphism E L⟩

def classDisc : Unmarked → ℕ :=
  Quotient.lift absDisc (by rintro E L ⟨e⟩; exact absDisc_congr e)

@[simp] theorem classDisc_classOf (E : EmbeddedField) :
    classDisc E.classOf = E.absDisc := rfl

/-- Normal images inside the fixed algebraic closure coincide. -/
theorem normal_unique {E L : EmbeddedField} (hE : Normal ℚ E.1) (he : E.classOf = L.classOf) :
    E = L := by
  let := hE
  obtain ⟨e⟩ := classOf_eq.mp he
  have hr := AlgHom.fieldRange_of_normal (L.1.val.comp e.toAlgHom)
  rw [← AlgHom.map_fieldRange, AlgEquiv.fieldRange_eq_top e,
    ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val] at hr
  exact Subtype.ext hr.symm


/-- Normal closure inside the same universe used for counting. -/
def galoisClosure (E : EmbeddedField) : EmbeddedField :=
  let : FiniteDimensional ℚ E.1 := E.2
  ⟨IntermediateField.normalClosure ℚ E.1 (AlgebraicClosure ℚ), inferInstance⟩

theorem le_galoisClosure (E : EmbeddedField) : E.1 ≤ E.galoisClosure.1 :=
  E.1.le_normalClosure

theorem galoisClosure_eq {E L : EmbeddedField} (h : E.classOf = L.classOf) :
    E.galoisClosure = L.galoisClosure := by
  obtain ⟨e⟩ := classOf_eq.mp h
  apply Subtype.ext
  change IntermediateField.normalClosure ℚ E.1 _ = IntermediateField.normalClosure ℚ L.1 _
  apply le_antisymm
  · apply normalClosure_le_iff.mpr
    intro f
    have hi := (f.comp e.symm.toAlgHom).fieldRange_le_normalClosure
    rwa [← AlgHom.map_fieldRange, AlgEquiv.fieldRange_eq_top e.symm,
      ← AlgHom.fieldRange_eq_map] at hi
  apply normalClosure_le_iff.mpr
  intro f
  have hi := (f.comp e.toAlgHom).fieldRange_le_normalClosure
  rwa [← AlgHom.map_fieldRange, AlgEquiv.fieldRange_eq_top e,
    ← AlgHom.fieldRange_eq_map] at hi

variable (G : Type*) [Group G]

def HasGroup (E : EmbeddedField) : Prop :=
  IsGalois ℚ E.1 ∧ Nonempty ((E.1 ≃ₐ[ℚ] E.1) ≃* G)

def gFields (X : ℝ) : Finset EmbeddedField :=
  (finite_at X).toFinset.filter (HasGroup G)

def total (X : ℝ) : ℝ := (gFields G X).card

variable {G}

@[simp] theorem mem_gFields {X : ℝ} {E : EmbeddedField} :
    E ∈ gFields G X ↔ (E.absDisc : ℝ) ≤ X ∧ HasGroup G E := by
  simp [gFields]

theorem HasGroup.degree {E : EmbeddedField} (h : HasGroup G E) :
    Module.finrank ℚ E.1 = Nat.card G := by
  let : FiniteDimensional ℚ E.1 := E.2
  let : IsGalois ℚ E.1 := h.1
  rw [← IsGalois.card_aut_eq_finrank]
  exact Nat.card_congr h.2.some.toEquiv

/-- Quotienting by unmarked isomorphism does not change this denominator. -/
theorem unmarked_total (G : Type*) [Group G] (X : ℝ) :
    (((gFields G X).image classOf).card : ℝ) = total G X := by
  unfold total
  rw [card_image_of_injOn]
  intro E he L _ hh
  let : IsGalois ℚ E.1 := (mem_gFields.mp he).2.1
  exact normal_unique inferInstance hh

end EmbeddedField

end BeyondBox.SpecializationFields
