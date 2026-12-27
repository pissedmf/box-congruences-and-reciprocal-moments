module

public import BeyondBox.SpecializationFields.Bijections

/-!
# Degree-one isomorphism components and generic field isomorphisms
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace FibreAlgebra

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {m : ℕ}

theorem fixes_image {T : Type*} [Field T] [Algebra k T] (f : T →ₐ[k] L) (σ : L ≃ₐ[k] L) :
    σ ∈ f.fieldRange.fixingSubgroup ↔ σ.toAlgHom.comp f = f := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    exact AlgHom.ext fun x => h _ ⟨x,rfl⟩
  intro h y hy
  obtain ⟨x,rfl⟩ := AlgHom.mem_fieldRange.mp hy
  exact DFunLike.congr_fun h x

/-- An equivariant bijection of the two sets of embeddings determines an
isomorphism of the original intermediate fields, with no marking. -/
theorem from_bijection [FiniteDimensional k L] [IsGalois k L]
    (A B : IntermediateField k L) (e : (A →ₐ[k] L) ≃ (B →ₐ[k] L))
    (h : ∀ (σ : L ≃ₐ[k] L) f, e (σ.toAlgHom.comp f) = σ.toAlgHom.comp (e f)) :
    Nonempty (A ≃ₐ[k] B) := by
  let f := e A.val
  have hf : A.fixingSubgroup = f.fieldRange.fixingSubgroup := by
    apply Subgroup.ext
    intro σ
    have hA := fixes_image A.val σ
    rw [A.fieldRange_val] at hA
    rw [hA,fixes_image]
    change _ ↔ σ.toAlgHom.comp (e A.val) = e A.val
    rw [← h,e.injective.eq_iff]
  have he : A = f.fieldRange := by
    rw [← IsGalois.fixedField_fixingSubgroup A,hf,IsGalois.fixedField_fixingSubgroup]
  exact ⟨(IntermediateField.equivOfEq he).trans f.equivFieldRange.symm⟩

/-- A generic function field inside a common finite Galois splitting field. -/
structure Generic (k L : Type*) [Field k] [Field L] [Algebra k L] (m : ℕ) where
  field : IntermediateField k L
  numbering : (field →ₐ[k] L) ≃ Fin m

namespace Generic

def action (A : Generic k L m) := actionOnEmbeddings A.numbering

theorem transitive [Normal k L] (A : Generic k L m) :
    ∀ i j, equivalentAt A.action i j := by
  intro i j
  let f := A.numbering.symm i
  let g := A.numbering.symm j
  let e := f.equivFieldRange.symm.trans g.equivFieldRange
  have he : (e.liftNormal L).toAlgHom.comp f = g := by
    apply AlgHom.ext
    intro x
    have ht := e.liftNormal_commutes L (f.equivFieldRange x)
    rw [show e (f.equivFieldRange x) = g.equivFieldRange x by
      unfold e; rw [AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]] at ht
    exact ht
  exact ⟨e.liftNormal L,by rw [action,on_embeddings,he]; exact A.numbering.apply_symm_apply j⟩

/-- A singleton orbit on the bijections is equivalent to an isomorphism
of the generic extensions. -/
theorem fixed_iff_iso [FiniteDimensional k L] [IsGalois k L] (A B : Generic k L m) :
    hasFixed (bijections A.action B.action) ↔ Nonempty (A.field ≃ₐ[k] B.field) := by
  rw [fixed_bijection_iff]
  constructor
  · rintro ⟨e,h⟩
    apply from_bijection A.field B.field ((A.numbering.trans e).trans B.numbering.symm)
    intro σ f
    have he := h σ (A.numbering f)
    simp only [action, on_embeddings, Equiv.symm_apply_apply] at he
    simp only [Equiv.trans_apply,he,Equiv.symm_apply_apply]
  rintro ⟨e⟩
  let u : (A.field →ₐ[k] L) ≃ (B.field →ₐ[k] L) := AlgEquiv.arrowCongr e AlgEquiv.refl
  have hu (σ : L ≃ₐ[k] L) (f : A.field →ₐ[k] L) :
      u (σ.toAlgHom.comp f) = σ.toAlgHom.comp (u f) := AlgHom.ext fun _ => rfl
  refine ⟨(A.numbering.symm.trans u).trans B.numbering,?_⟩
  intro σ i
  simp only [action, on_embeddings, Equiv.trans_apply,Equiv.symm_apply_apply,hu]

end Generic

end FibreAlgebra

end BeyondBox.SpecializationFields
