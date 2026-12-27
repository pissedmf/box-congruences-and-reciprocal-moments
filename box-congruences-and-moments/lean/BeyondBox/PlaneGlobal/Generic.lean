module

public import BeyondBox.PlaneGlobal.Integral
public import BeyondBox.PlaneGlobal.Flat

/-!
# Noether normalization gives a generic point of large transcendence rank
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments.Dimension BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k ι A : Type} [Field k] [Fintype ι] [CommRing A] [Algebra k A]
  {V : Set (ι → k)} {n : ℕ}

theorem independent_image {K : Type} [Field K] [Algebra k K] (x : ι → K)
    (f : Fin n → MvPolynomial ι k) (h : AlgebraicIndependent k (aeval x ∘ f)) :
    n ≤ coordinateRank k x := by
  let M := AlgebraicIndependent.matroid k K
  apply Nat.cast_le (α := ℕ∞) |>.mp
  rw [rank_cast,← independent_rank h,← M.eRk_closure_eq (Set.range x)]
  apply M.eRk_mono
  intro y hy
  obtain ⟨i,rfl⟩ := hy
  rw [show M = AlgebraicIndependent.matroid k K from rfl,AlgebraicIndependent.matroid_closure_eq]
  let B := Algebra.adjoin k (Set.range x)
  have hm : aeval x (f i) ∈ B := by
    induction f i using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact B.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul,aeval_X]
      exact B.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self j))
  exact isAlgebraic_algebraMap (A := K) (⟨_,hm⟩ : B)

theorem field_point (g : MvPolynomial (Fin n) k →ₐ[k] A)
    (hi : Function.Injective g) (hg : g.toRingHom.IsIntegral) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (ψ : A →ₐ[k] K),
      Function.Injective (ψ.comp g) := by
  let R := MvPolynomial (Fin n) k
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨hg⟩
  have h : Ideal.under R (⊥ : Ideal A) ≤ ⊥ := by
    intro x hx
    change g x = 0 at hx
    exact hi (hx.trans (map_zero g).symm)
  obtain ⟨Q,_,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal R) ⊥ h
  let K := FractionRing (A ⧸ Q)
  let ψ := (IsScalarTower.toAlgHom k (A ⧸ Q) K).comp (Ideal.Quotient.mkₐ k Q)
  refine ⟨K,inferInstance,inferInstance,ψ,?_⟩
  intro x y hxy
  have h₁ : Ideal.Quotient.mk Q (g (x-y)) = 0 := by
    rw [map_sub,map_sub,sub_eq_zero]
    exact IsFractionRing.injective (A ⧸ Q) K hxy
  have h₂ : x-y ∈ Ideal.under R Q := by
    change g (x-y) ∈ Q
    exact Ideal.Quotient.eq_zero_iff_mem.mp h₁
  rw [he,Ideal.mem_bot,sub_eq_zero] at h₂
  exact h₂

theorem generic (h0 : 0 ∈ V) : Nonempty (GenericPoint V) := by
  let I := vanishingIdeal k V
  let A := MvPolynomial ι k ⧸ I
  have : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr (by
    intro he
    have hu : (1 : MvPolynomial ι k) ∈ I := he.symm ▸ Submodule.mem_top
    have hz := mem_vanishingIdeal_iff.mp hu 0 h0
    exact one_ne_zero ((map_one _).symm.trans hz))
  obtain ⟨s,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨K,_,_,ψ,hψ⟩ := field_point g hi hg
  let a := ψ.comp (Ideal.Quotient.mkₐ k I)
  let x (i) := a (X i)
  have ha : aeval x = a := algHom_ext fun i => aeval_X _ _
  refine ⟨⟨K,x,?_,(image_tests h0 g hg).trans ?_⟩⟩
  · intro P hp
    rw [ha,AlgHom.comp_apply,Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr (show P ∈ I from mem_vanishingIdeal_iff.mpr (by
        intro z hz
        rw [aeval_eq_eval]
        exact hp z hz)),map_zero]
  choose f hf using fun i => Ideal.Quotient.mkₐ_surjective k I (g (X i))
  apply independent_image x f
  rw [algebraicIndependent_iff_injective_aeval]
  have he : aeval (aeval x ∘ f) = ψ.comp g := by
    apply algHom_ext
    intro i
    rw [aeval_X,Function.comp_apply,ha,AlgHom.comp_apply,AlgHom.comp_apply,← hf i]
  rw [he]
  exact hψ

end BeyondBox.PlaneGlobal
