module

public import BeyondBox.FibreFamily.Fields
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# The lifted projection is algebraically independent over the rational base
-/

@[expose] public section

noncomputable section

open Finset IntermediateField Module BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

open scoped IntermediateField.algebraAdjoinAdjoin

variable {K k ι J : Type} [Field K] [Field k] {D : Scale K} {r : K}
  [Algebra k K] [Algebra k D.Res] {x : ι → D.ring} {t : ℝ}

theorem IndependentLifts.generic (H : IndependentLifts k D x) (hr : D.Exact r t)
    (ht : 0 < t) :
    AlgebraicIndependent (Projection.parameter k r) (D.ring.subtype ∘ x) := by
  let y := D.ring.subtype ∘ x
  let B := adjoin k (Set.range y)
  let a : Unit → K := fun _ => r
  have ht' : Transcendental B r := by
    change Transcendental B.toSubfield r
    rintro ⟨p,hp,he⟩
    obtain ⟨i,u,hu,_,hn⟩ := root_leading H.trivial hr ht hp
    exact (mul_ne_zero (pow_ne_zero i hr.nz) ((D.unit_iff u).mp hn).nz)
      (hu.symm.trans he)
  have h₁ : AlgebraicIndependent B a := algebraicIndependent_unique_type_iff.mpr ht'
  have h₂ : Set.range y ⊆ Set.range (algebraMap B K) := by
    rintro z ⟨i,rfl⟩
    exact ⟨⟨_,subset_adjoin k _ (Set.mem_range_self i)⟩,rfl⟩
  have h₃ := H.independent.sumElim_of_tower h₂ h₁
  have h₄ : AlgebraicIndependent k (Sum.elim y a) := by
    have h := h₃.comp _ (Equiv.sumComm ι Unit).injective
    have he : Sum.elim a (D.ring.subtype ∘ x) ∘ (Equiv.sumComm ι Unit) = Sum.elim y a := by
      funext i
      cases i <;> rfl
    rwa [he] at h
  have h₅ := (AlgebraicIndependent.sumElim_iff.mp h₄).2
  have he : Set.range a = {r} := by ext z; simp [a,eq_comm]
  rw [he] at h₅
  exact h₅.extendScalars (adjoin k {r})

theorem piece_free {F L : Type} [Field F] [Field L] [Algebra F L] {y : ι → L}
    (h : AlgebraicIndependent F y) (n : ℕ) :
    finrank F (piece F y n) = finrank F (MvPolynomial.restrictTotalDegree ι F n) := by
  have hinj : Function.Injective (MvPolynomial.aeval y : MvPolynomial ι F →ₐ[F] L).toLinearMap :=
    algebraicIndependent_iff_injective_aeval.mp h
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

namespace Projection

def profile (k : Type) [Field k] [Algebra k K] (r : K) (D : Scale K) (x : ι → D.ring)
    (n d : ℕ) :=
  Profile (fun u => finrank (parameter k r)
    (MvPolynomial.restrictTotalDegree (Fin n) (parameter k r) u))
    (fun u => finrank (parameter k r) (piece (parameter k r) (D.ring.subtype ∘ x) u)) d

def growth_of_profile {n d : ℕ} (f : Fin n → ι) (H : IndependentLifts k D (x ∘ f))
    (hr : D.Exact r t) (ht : 0 < t) (h : profile k r D x n d) : growth k r D x f d := by
  letI := coeff k r D (x ∘ f)
  letI := tower k r D (x ∘ f)
  have h₁ : AlgebraicIndependent (parameter k r) (chosen k r D (x ∘ f)) :=
    AlgebraicIndependent.of_comp
      (IsScalarTower.toAlgHom (parameter k r) (coordinate k r D (x ∘ f)) K)
      (H.generic hr ht)
  have h₂ := funext (piece_free h₁)
  unfold growth
  rw [h₂]
  exact h

end Projection

end BeyondBox.FibreFamily
