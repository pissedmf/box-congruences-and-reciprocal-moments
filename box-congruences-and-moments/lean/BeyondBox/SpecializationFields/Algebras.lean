module

public import BeyondBox.SpecializationFields.Arithmetic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Actual finite reduced fibre algebras and their Galois sets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

/-- A finite reduced commutative rational algebra. Over the rationals these
are the finite étale algebras, including the disconnected fibres. -/
structure FibreAlgebra where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra ℚ carrier]
  [finite : FiniteDimensional ℚ carrier]
  [reduced : IsReduced carrier]

attribute [instance] FibreAlgebra.ring FibreAlgebra.alg FibreAlgebra.finite FibreAlgebra.reduced

namespace FibreAlgebra

abbrev Omega := AlgebraicClosure ℚ
abbrev Absolute := Omega ≃ₐ[ℚ] Omega
abbrev Sheet (A : FibreAlgebra) := A.carrier →ₐ[ℚ] Omega

def same : Setoid FibreAlgebra where
  r A B := Nonempty (A.carrier ≃ₐ[ℚ] B.carrier)
  iseqv := by
    constructor
    · intro A
      exact ⟨AlgEquiv.refl⟩
    · rintro A B ⟨e⟩
      exact ⟨e.symm⟩
    · rintro A B C ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

abbrev Label := Quotient same

def label (A : FibreAlgebra) : Label := Quotient.mk same A

theorem label_eq {A B : FibreAlgebra} :
    A.label = B.label ↔ Nonempty (A.carrier ≃ₐ[ℚ] B.carrier) :=
  ⟨Quotient.exact,@Quotient.sound _ same A B⟩

def ofField (E : EmbeddedField) : FibreAlgebra where
  carrier := E.1
  finite := E.2

def connected (k : Label) : Prop := ∃ E : EmbeddedField, (ofField E).label = k

theorem connected_iff (A : FibreAlgebra) : connected A.label ↔ IsField A.carrier := by
  constructor
  · rintro ⟨E,hE⟩
    obtain ⟨e⟩ := label_eq.mp hE
    change E.1 ≃ₐ[ℚ] A.carrier at e
    refine ⟨⟨e 0,e 1,e.injective.ne zero_ne_one⟩,fun x y => mul_comm x y,?_⟩
    intro x hx
    have hn : e.symm x ≠ 0 := by simpa using hx
    refine ⟨e (e.symm x)⁻¹,?_⟩
    simpa only [map_mul,e.apply_symm_apply,map_one] using
      congrArg e (mul_inv_cancel₀ hn)
  intro h
  let : Field A.carrier := h.toField
  let f : A.carrier →ₐ[ℚ] Omega := IsAlgClosed.lift
  let E : EmbeddedField := ⟨f.fieldRange,Module.Finite.of_surjective
    f.equivFieldRange.toLinearMap f.equivFieldRange.surjective⟩
  exact ⟨E,label_eq.mpr ⟨f.equivFieldRange.symm⟩⟩

/-- A point annihilated by every geometric sheet lies in every prime
ideal. Reducedness removes the resulting nilpotent. -/
theorem separated (A : FibreAlgebra) {x : A.carrier}
    (h : ∀ f : A.Sheet, f x = 0) : x = 0 := by
  apply isNilpotent_iff_eq_zero.mp
  apply nilpotent_iff_mem_prime.mpr
  intro P hp
  let : P.IsPrime := hp
  let q := Ideal.Quotient.mkₐ ℚ P
  let : FiniteDimensional ℚ (A.carrier ⧸ P) :=
    Module.Finite.of_surjective q.toLinearMap (Ideal.Quotient.mkₐ_surjective ℚ P)
  let : Field (A.carrier ⧸ P) :=
    (isField_of_isIntegral_of_isField' (Field.toIsField ℚ)).toField
  let e : (A.carrier ⧸ P) →ₐ[ℚ] Omega := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact e.injective ((h (e.comp q)).trans (map_zero e).symm)

/-- Orbits of the absolute Galois action are transitive exactly for fields. -/
theorem transitive_iff (A : FibreAlgebra) (nonempty : Nonempty A.Sheet) :
    connected A.label ↔ ∀ f g : A.Sheet, ∃ σ : Absolute, σ.toAlgHom.comp f = g := by
  rw [connected_iff]
  constructor
  · intro h f g
    let : Field A.carrier := h.toField
    let e := f.equivFieldRange.symm.trans g.equivFieldRange
    refine ⟨e.liftNormal Omega,?_⟩
    apply AlgHom.ext
    intro x
    have he := e.liftNormal_commutes Omega (f.equivFieldRange x)
    rw [show e (f.equivFieldRange x) = g.equivFieldRange x by
      unfold e; rw [AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]] at he
    exact he
  intro h
  obtain ⟨f⟩ := nonempty
  have hf : Function.Injective f := by
    intro x y he
    apply sub_eq_zero.mp
    apply A.separated
    intro g
    obtain ⟨σ,rfl⟩ := h f g
    rw [AlgHom.comp_apply,map_sub,he,sub_self,map_zero]
  let : IsDomain A.carrier := hf.isDomain f
  exact isField_of_isIntegral_of_isField' (Field.toIsField ℚ)

/-- All algebra isomorphisms are used, regardless of any specified marking
on a Galois group. The induced sheet bijection intertwines the two actions. -/
theorem relabel {A B : FibreAlgebra} (h : A.label = B.label) :
    ∃ e : A.Sheet ≃ B.Sheet, ∀ (σ : Absolute) (f : A.Sheet),
      e (σ.toAlgHom.comp f) = σ.toAlgHom.comp (e f) := by
  obtain ⟨e⟩ := label_eq.mp h
  refine ⟨AlgEquiv.arrowCongr e AlgEquiv.refl,?_⟩
  intro σ f
  exact AlgHom.ext fun _ => rfl

end FibreAlgebra

end BeyondBox.SpecializationFields
