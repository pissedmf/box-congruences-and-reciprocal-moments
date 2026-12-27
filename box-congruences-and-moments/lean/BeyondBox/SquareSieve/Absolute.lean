module

public import BeyondBox.SquareSieve.Fields
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Open kernels and fields inside an algebraic closure of the rationals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open InfiniteGalois Function

abbrev ClosureQ := AlgebraicClosure ℚ
abbrev GQ := ClosureQ ≃ₐ[ℚ] ClosureQ
abbrev QField := IntermediateField ℚ ClosureQ

/-- A prolongation over each rational prime. -/
structure PrimePlaces where
  v : ℕ → ValuationSubring ClosureQ
  residue : ∀ p : ℕ, p.Prime → CharP (IsLocalRing.ResidueField (v p)) p

def absoluteInertia (A : ValuationSubring ClosureQ) : Subgroup GQ :=
  (A.inertiaSubgroup ℚ).map (A.decompositionSubgroup ℚ).subtype

def totallyRealPart : QField :=
  (NumberField.maximalRealSubfield ClosureQ).toIntermediateField
    (fun q => by simp)

abbrev fixedOf (H : Subgroup GQ) : QField := IntermediateField.fixedField H

/-- The zero extension of the absolute discriminant to infinite fields.
Every family below includes a proof of finite degree. -/
def absoluteDisc (E : QField) : ℕ :=
  if h : NumberField E then (@NumberField.discr E _ h).natAbs else 0

theorem absoluteDisc_eq (E : QField) [h : NumberField E] :
    absoluteDisc E = (NumberField.discr E).natAbs := dite_eq_left h

def PrimePlaces.data (v : PrimePlaces) : Places GQ where
  infinity := totallyRealPart.fixingSubgroup
  inertia p := absoluteInertia (v.v p)
  disc H := absoluteDisc (fixedOf H)

theorem fix_open {H : Subgroup GQ} (h : IsOpen (H : Set GQ)) :
    (fixedOf H).fixingSubgroup = H :=
  InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := ClosureQ)
    ⟨H,H.isClosed_of_isOpen h⟩

theorem number_open {H : Subgroup GQ} (h : IsOpen (H : Set GQ)) :
    NumberField (fixedOf H) := by
  have : FiniteDimensional ℚ (fixedOf H) :=
    (isOpen_iff_finite (fixedOf H)).mp (by rw [fix_open h]; exact h)
  exact NumberField.of_module_finite ℚ _

theorem rank_open {H : Subgroup GQ} (h : IsOpen (H : Set GQ)) :
    Module.finrank ℚ (fixedOf H) = H.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fix_open h]

theorem galois_open {H : Subgroup GQ} [H.Normal] (h : IsOpen (H : Set GQ)) :
    IsGalois ℚ (fixedOf H) := by
  rw [← normal_iff_isGalois,fix_open h]
  infer_instance


theorem le_fields_iff (E F : QField) :
    E ≤ F ↔ F.fixingSubgroup ≤ E.fixingSubgroup := by
  simpa only [InfiniteGalois.fixedField_fixingSubgroup] using
    IntermediateField.le_fixedField_iff_le_fixingSubgroup F.fixingSubgroup E

theorem real_open {H : Subgroup GQ} (h : IsOpen (H : Set GQ)) :
    NumberField.IsTotallyReal (fixedOf H) ↔ totallyRealPart.fixingSubgroup ≤ H := by
  have hreal : NumberField.IsTotallyReal (fixedOf H) ↔ fixedOf H ≤ totallyRealPart :=
    NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := (fixedOf H).toSubfield)
  rw [hreal,le_fields_iff,fix_open h]

theorem iso_open {B : Type*} [Group B] {ρ : GQ →* B}
    (ho : IsOpen (ρ.ker : Set GQ)) (hρ : Surjective ρ) :
    Nonempty (((fixedOf ρ.ker) ≃ₐ[ℚ] (fixedOf ρ.ker)) ≃* B) := by
  let H : ClosedSubgroup GQ := ⟨ρ.ker,ρ.ker.isClosed_of_isOpen ho⟩
  have : H.Normal := inferInstanceAs ρ.ker.Normal
  exact ⟨(normalAutEquivQuotient H).symm.trans (QuotientGroup.quotientKerEquivOfSurjective ρ hρ)⟩

theorem quintic_open {ρ : GQ →* A5} (ho : IsOpen (ρ.ker : Set GQ)) (hρ : Surjective ρ) :
    IsOpen (quintic ρ : Set GQ) :=
  Subgroup.isOpen_mono (show ρ.ker ≤ quintic ρ by
    rw [← quintic_core hρ]
    exact Subgroup.normalCore_le _) ho

theorem quintic_closure {ρ : GQ →* A5} (ho : IsOpen (ρ.ker : Set GQ)) (hρ : Surjective ρ) :
    IntermediateField.normalClosure ℚ (fixedOf (quintic ρ)) ClosureQ = fixedOf ρ.ker := by
  have : IsGalois ℚ (fixedOf ρ.ker) := galois_open ho
  apply le_antisymm
  · rw [IntermediateField.normalClosure_le_iff_of_normal, le_fields_iff, fix_open ho,
      fix_open (quintic_open ho hρ),← quintic_core hρ]
    exact Subgroup.normalCore_le _
  · let F := IntermediateField.normalClosure ℚ (fixedOf (quintic ρ)) ClosureQ
    have : IsGalois ℚ F := IsGalois.normalClosure ℚ (fixedOf (quintic ρ)) ClosureQ
    have : F.fixingSubgroup.Normal := (normal_iff_isGalois F).mpr this
    change fixedOf ρ.ker ≤ F
    rw [le_fields_iff,fix_open ho,← quintic_core hρ,Subgroup.normal_le_normalCore,
      ← fix_open (quintic_open ho hρ),← le_fields_iff]
    exact IntermediateField.le_normalClosure _

end BeyondBox.SquareSieve
