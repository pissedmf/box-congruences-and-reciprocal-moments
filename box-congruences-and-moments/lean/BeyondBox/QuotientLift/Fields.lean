module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Counting unmarked Galois fields in a fixed algebraic closure
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Finset IntermediateField

abbrev Qbar := AlgebraicClosure ℚ
abbrev ΓQ := Gal(Qbar/ℚ)
abbrev Inside := IntermediateField ℚ Qbar

/-- Absolute field discriminant. All counts below restrict to finite extensions. -/
def absDisc (E : Inside) : ℕ :=
  if h : FiniteDimensional ℚ E then
    haveI : NumberField E := @NumberField.mk _ _ inferInstance h
    (NumberField.discr E).natAbs
  else 0

lemma absDisc_eq (E : Inside) [NumberField E] :
    absDisc E = (NumberField.discr E).natAbs := by
  unfold absDisc
  rw [dite_eq_left (show FiniteDimensional ℚ E from inferInstance)]

lemma absDisc_pos (E : Inside) (h : FiniteDimensional ℚ E) : 0 < absDisc E := by
  have : NumberField E := @NumberField.mk _ _ inferInstance h
  rw [absDisc_eq, Int.natAbs_pos]
  exact NumberField.discr_ne_zero E

def HasGroup (G : Type*) [Group G] (E : Inside) : Prop :=
  IsGalois ℚ E ∧ Nonempty (Gal(E/ℚ) ≃* G)

/-- Counting Galois subfields of one algebraic closure counts isomorphism classes. -/
lemma equal_of_iso {E F : Inside} [Normal ℚ E] (e : E ≃ₐ[ℚ] F) : E = F := by
  have h := AlgHom.fieldRange_of_normal (F.val.comp e.toAlgHom)
  rw [← h]
  ext x
  change (∃ y : E, (e y : Qbar) = x) ↔ x ∈ F
  constructor
  · rintro ⟨y,rfl⟩
    exact (e y).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩, by rw [e.apply_symm_apply]⟩

def fieldSet (P : Inside → Prop) (X : ℝ) : Set Inside :=
  {E | FiniteDimensional ℚ E ∧ P E ∧ (absDisc E : ℝ) ≤ X}

/-- A direct use of Hermite finiteness in the chosen algebraic closure. -/
lemma fieldSet_finite (P : Inside → Prop) (X : ℝ) : (fieldSet P X).Finite := by
  apply ((NumberField.finite_of_discr_bdd Qbar ⌈X⌉₊).image Subtype.val).subset
  intro E he
  obtain ⟨hfin,_,hx⟩ := he
  have : NumberField E := @NumberField.mk _ _ inferInstance hfin
  refine ⟨⟨E,hfin⟩, ?_, rfl⟩
  have hd : absDisc E ≤ ⌈X⌉₊ := by exact_mod_cast hx.trans (Nat.le_ceil X)
  rw [absDisc_eq] at hd
  change |NumberField.discr E| ≤ (⌈X⌉₊ : ℤ)
  rw [← Int.natCast_natAbs]
  exact_mod_cast hd

def fields (P : Inside → Prop) (X : ℝ) := (fieldSet_finite P X).toFinset

def fieldCount (P : Inside → Prop) (X : ℝ) : ℝ := (fields P X).card

@[simp] lemma mem_fields {P : Inside → Prop} {X : ℝ} {E : Inside} :
    E ∈ fields P X ↔ FiniteDimensional ℚ E ∧ P E ∧ (absDisc E : ℝ) ≤ X :=
  Set.Finite.mem_toFinset _

lemma fieldCount_mono {P Q : Inside → Prop} (h : ∀ E, P E → Q E) (X : ℝ) :
    fieldCount P X ≤ fieldCount Q X := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro E he
  obtain ⟨hd,hp,hx⟩ := mem_fields.mp he
  exact mem_fields.mpr ⟨hd,h E hp,hx⟩

/-- The absolute Galois group with its Krull topology. -/
theorem closure_galois : IsGalois ℚ Qbar := by
  exact isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
end BeyondBox.QuotientLift
