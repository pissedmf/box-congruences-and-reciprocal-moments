module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Restriction to number fields and Galois groups of composita
-/

@[expose] public section

noncomputable section

open IntermediateField Function
open scoped Classical

namespace BeyondBox.FieldProducts

abbrev Closure := AlgebraicClosure ℚ
abbrev Absolute := Gal(Closure/ℚ)
abbrev Inside := IntermediateField ℚ Closure

section Embeddings

variable (E : Type) [Field E] [NumberField E]

def embed : E →ₐ[ℚ] Closure := IsAlgClosed.lift
def inside : Inside := (embed E).fieldRange

theorem inside_finite : FiniteDimensional ℚ (inside E) :=
  Module.Finite.of_surjective (embed E).equivFieldRange.toLinearEquiv.toLinearMap
    (embed E).equivFieldRange.surjective

variable [IsGalois ℚ E]

/-- Restriction via an embedding into a chosen algebraic closure. -/
def res : Absolute →* Gal(E/ℚ) :=
  let : Algebra E Closure := (embed E).toRingHom.toAlgebra
  let : IsScalarTower ℚ E Closure :=
    .of_algebraMap_eq fun a ↦ ((embed E).commutes a).symm
  AlgEquiv.restrictNormalHom E

theorem res_surj : Surjective (res E) := by
  let : Algebra E Closure := (embed E).toRingHom.toAlgebra
  let : IsScalarTower ℚ E Closure :=
    .of_algebraMap_eq fun a ↦ ((embed E).commutes a).symm
  exact AlgEquiv.restrictNormalHom_surjective Closure

theorem res_ker : (res E).ker = (inside E).fixingSubgroup := by
  let : Algebra E Closure := (embed E).toRingHom.toAlgebra
  let : IsScalarTower ℚ E Closure :=
    .of_algebraMap_eq fun a ↦ ((embed E).commutes a).symm
  have he : IsScalarTower.toAlgHom ℚ E Closure = embed E := AlgHom.ext fun _ ↦ rfl
  unfold inside
  rw [← he]
  exact AlgEquiv.ker_restrictNormalHom E

end Embeddings

variable {J : Type*} {S : Type*} [Group S]

/-- Fixing a compositum is equivalent to fixing every factor. -/
theorem fixing_family (F : J → Inside) :
    (⨆ i, F i).fixingSubgroup = ⨅ i, (F i).fixingSubgroup := by
  refine le_antisymm (le_iInf fun i ↦ fixingSubgroup_le (le_iSup F i)) ?_
  apply (le_fixedField_iff_le_fixingSubgroup _ _).mp
  exact iSup_le fun i ↦ (le_fixedField_iff_le_fixingSubgroup _ _).mpr
    (iInf_le (fun i ↦ (F i).fixingSubgroup) i)

/-- The compositum relative to the base field. -/
def relative (K : Inside) (F : J → Inside) : IntermediateField K Closure :=
  extendScalars (le_sup_left : K ≤ K ⊔ ⨆ i, F i)

/-- Realize a family of absolute Galois representations as the
automorphism group of the actual compositum over the base. -/
theorem relative_group [Finite J] (K : Inside) (F : J → Inside)
    [FiniteDimensional ℚ K] [∀ i, FiniteDimensional ℚ (F i)]
    (ρ : J → Absolute →* S) (hk : ∀ i, (ρ i).ker = (F i).fixingSubgroup)
    (hs : ∀ a : J → S, ∃ σ ∈ K.fixingSubgroup, ∀ i, ρ i σ = a i) :
    FiniteDimensional ℚ ↥(K ⊔ ⨆ i, F i) ∧
    IsGalois K (relative K F) ∧ Nonempty (Gal((relative K F)/K) ≃* (J → S)) := by
  let r := K.fixingSubgroup.subtype.comp K.fixingSubgroupEquiv.symm.toMonoidHom
  let φ : Gal(Closure/K) →* (J → S) := MonoidHom.pi fun i ↦ (ρ i).comp r
  have hφ : Surjective φ := by
    intro a
    obtain ⟨σ, hσ, he⟩ := hs a
    let τ : K.fixingSubgroup := ⟨σ, hσ⟩
    refine ⟨K.fixingSubgroupEquiv τ, funext fun i ↦ ?_⟩
    change ρ i (K.fixingSubgroupEquiv.symm (K.fixingSubgroupEquiv τ)) = a i
    rw [MulEquiv.symm_apply_apply]
    exact he i
  have hker : φ.ker = (relative K F).fixingSubgroup := by
    ext σ
    have he : σ ∈ (relative K F).fixingSubgroup ↔ r σ ∈ (K ⊔ ⨆ i, F i).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
      rfl
    rw [he, fixingSubgroup_sup, fixing_family, Subgroup.mem_inf, Subgroup.mem_iInf,
      and_iff_right (show r σ ∈ K.fixingSubgroup from (K.fixingSubgroupEquiv.symm σ).property),
      MonoidHom.mem_ker, funext_iff]
    simp only [← hk, MonoidHom.mem_ker]
    rfl
  have hgal : IsGalois K (relative K F) := (InfiniteGalois.normal_iff_isGalois _).mp
    (by rw [← hker]; infer_instance)
  let e : Gal(Closure/K) ⧸ φ.ker ≃* Gal((relative K F)/K) :=
    QuotientGroup.liftEquiv _ (AlgEquiv.restrictNormalHom_surjective Closure)
      (hker.trans (relative K F).restrictNormalHom_ker.symm)
  exact ⟨inferInstance, hgal, ⟨e.symm.trans (QuotientGroup.liftEquiv _ hφ rfl)⟩⟩

end BeyondBox.FieldProducts
