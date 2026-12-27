module

public import BeyondBox.CurveValuation.Uniform

/-!
# Finite witness choices work in both coordinate orders
-/

@[expose] public section

noncomputable section

open Filter Finset BeyondBox.Size BeyondBox.FibreFamily BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.CurveValuation

open Geometric

variable {d N : ℕ} {γ : Fin 2 → ℝ} {ζ : ℝ}

namespace Geometric

open Polynomial

variable {F : Type} [Field F] (G : MvPolynomial (Fin 2) F) (z : Fin 2 → F)
  (κ : Fin 2 → ℕ)

def evalTest : FibreFamily.Test →+* F :=
  MvPolynomial.eval₂Hom (Int.castRingHom F) (Sum.elim z G.coeff)

def initial (d : ℕ) : Parameters d →+* F :=
  MvPolynomial.eval₂Hom (Int.castRingHom F) (Sum.elim z G.coeff ∘ embedIndex d)

theorem test_eval (p : Parameters d) : evalTest G z (witness p) = initial G z d p := by
  rw [evalTest,witness,MvPolynomial.eval₂Hom_rename]
  rfl

theorem polynomial_initial (h : G.totalDegree ≤ d) :
    (equation d).map (initial G z d) = G := by
  have hs : G.support ⊆ shape d := by
    intro e he
    have ht := (MvPolynomial.le_totalDegree he).trans h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at ht
    exact in_shape ht
  rw [equation,map_sum]
  refine Eq.trans ?_ (Eq.trans (sum_subset hs (fun e _ he => ?_)).symm G.as_sum.symm)
  · conv => rhs; rw [← sum_attach]
    refine sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.map_monomial,initial,MvPolynomial.eval₂Hom_X']
    rfl
  rw [MvPolynomial.notMem_support_iff.mp he,map_zero]

theorem exceptional_flip (h : Osculation.Exceptional G z κ) :
    Osculation.Exceptional (MvPolynomial.rename flip G) (z ∘ flip) (κ ∘ flip) := by
  obtain ⟨p,hp,⟨hd,ha⟩,i,hi⟩ := h
  refine ⟨p ∘ flip,fun j => hp _,⟨fun j => hd _,?_⟩,flip i,?_⟩
  · rw [Function.comp_apply,Function.comp_apply,flip_zero,flip_one,add_comm (κ 1)]
    change X^(κ 0+κ 1+1) ∣ MvPolynomial.eval₂Hom (algebraMap F F[X])
      (fun j => p (flip j)) (MvPolynomial.rename flip G)
    rw [eval_flip]
    exact ha
  rwa [Function.comp_apply,FibreFamily.flip_flip]

theorem turned_eval (P : FibreFamily.Test) :
    evalTest G z P.turned = evalTest (MvPolynomial.rename flip G) (z ∘ flip) P := by
  rw [evalTest,Test.turned,MvPolynomial.eval₂Hom_rename,evalTest]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext a
  cases a with
  | inl j => rfl
  | inr e => exact (coeff_flip G e).symm

variable [IsAlgClosed F]

theorem initial_criterion (h : G.totalDegree ≤ d) :
    ¬ Osculation.Exceptional G z κ ↔ ∃ p ∈ Osculation.tests (equation d) (point d) κ,
      evalTest G z (witness p) ≠ 0 := by
  have hp : initial G z d ∘ point d = z := by
    funext j
    rw [Function.comp_apply,point,initial,MvPolynomial.eval₂Hom_X']
    rfl
  have hr := Osculation.criterion (equation d) (point d) κ (initial G z d)
  rw [polynomial_initial G z h,hp] at hr
  simpa only [test_eval] using hr

theorem criterion (h : G.totalDegree ≤ d) :
    ¬ Osculation.Exceptional G z κ ↔ ∃ p ∈ flags d κ, evalTest G z (flag p) ≠ 0 := by
  constructor
  · intro hn
    have hn' : ¬ Osculation.Exceptional (MvPolynomial.rename flip G) (z ∘ flip) (κ ∘ flip) := by
      intro he
      apply hn
      simpa only [MvPolynomial.rename_rename,show (FibreFamily.flip ∘ FibreFamily.flip) = id from funext FibreFamily.flip_flip,
        MvPolynomial.rename_id,AlgHom.id_apply,Function.comp_assoc,Function.comp_id] using
        exceptional_flip _ _ _ he
    obtain ⟨p,hp,h₁⟩ := (initial_criterion G z κ h).mp hn
    obtain ⟨q,hq,h₂⟩ := (initial_criterion _ _ _ ((MvPolynomial.totalDegree_rename_le
      flip G).trans h)).mp hn'
    refine ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,?_⟩
    rw [flag,map_mul,turned_eval]
    exact mul_ne_zero h₁ h₂
  rintro ⟨⟨p,q⟩,hp,hn⟩
  rw [flag,map_mul] at hn
  exact (initial_criterion G z κ h).mpr ⟨p,(mem_product.mp hp).1,(mul_ne_zero_iff.mp hn).1⟩

end Geometric

end BeyondBox.CurveValuation
