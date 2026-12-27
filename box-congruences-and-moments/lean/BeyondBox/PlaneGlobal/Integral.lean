module

public import BeyondBox.PlaneGlobal.Height
public import Mathlib.RingTheory.NoetherNormalization

/-!
# Finite test cuts from integral coordinates on an affine image
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments.Dimension
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k ι A : Type} [Field k] [Fintype ι] [CommRing A] [Algebra k A]
  {V : Set (ι → k)} {n : ℕ}

theorem finite_values (g : MvPolynomial (Fin n) k →ₐ[k] A) (hg : g.toRingHom.IsIntegral)
    (a : A) (u : A →ₐ[k] k) :
    {x : k | ∃ v : A →ₐ[k] k, v.comp g = u.comp g ∧ v a = x}.Finite := by
  obtain ⟨P,hp,he⟩ := hg a
  apply (Polynomial.finite_setOfPred_isRoot (hp.map (u.comp g).toRingHom).ne_zero).subset
  rintro _ ⟨v,hv,rfl⟩
  have ht := congrArg v.toRingHom he
  rw [Polynomial.hom_eval₂,map_zero] at ht
  rw [Set.mem_ofPred_eq,← hv,Polynomial.IsRoot.def,← Polynomial.eval₂_eq_eval_map]
  exact ht

def atPoint (x : ι → k) (h : x ∈ V) :
    (MvPolynomial ι k ⧸ vanishingIdeal k V) →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (aeval x) (fun _ hp => mem_vanishingIdeal_iff.mp hp x h)

theorem image_tests (h0 : 0 ∈ V) (g : MvPolynomial (Fin n) k →ₐ[k]
    (MvPolynomial ι k ⧸ vanishingIdeal k V)) (hg : g.toRingHom.IsIntegral) :
    number V 0 ≤ n := by
  let I := vanishingIdeal k V
  let q := Ideal.Quotient.mkₐ k I
  choose f hf using fun i => Ideal.Quotient.mkₐ_surjective k I (g (X i))
  let eqn (i) := f i - C (eval 0 (f i))
  let u := atPoint 0 h0
  have hinit (i) : eval 0 (eqn i) = 0 := by simp [eqn]
  have hfin : {x ∈ V | ∀ i, eval x (eqn i) = 0}.Finite := by
    apply (Set.Finite.pi (fun i => finite_values g hg (q (X i)) u)).subset
    rintro x ⟨hx,he⟩ i _
    let v := atPoint x hx
    refine ⟨v,algHom_ext (fun j => ?_),?_⟩
    · rw [AlgHom.comp_apply,AlgHom.comp_apply,← hf j]
      have hw := he j
      dsimp only [eqn] at hw
      rw [map_sub,eval_C,sub_eq_zero] at hw
      rw [← aeval_eq_eval,← aeval_eq_eval] at hw
      exact hw
    change aeval x (X i : MvPolynomial ι k) = x i
    exact aeval_X _ _
  let H : Tests V 0 (Fin n) := ⟨eqn,hinit,hfin⟩
  exact H.bound.trans_eq (Fintype.card_fin n)

end BeyondBox.PlaneGlobal
