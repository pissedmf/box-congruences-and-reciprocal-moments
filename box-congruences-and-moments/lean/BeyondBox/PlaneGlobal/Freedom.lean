module

public import BeyondBox.PlaneGlobal.Spread
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Scaled independent coordinates remain free over the parameter ring
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.PlaneGlobal

open scoped Polynomial

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

private def axes (a : ι → k) : MvPolynomial ι k →+* MvPolynomial ι k :=
  eval₂Hom C (fun i => C (a i) * X i)

private theorem axes_inverse {a : ι → k} (h : ∀ i, a i ≠ 0) (P : MvPolynomial ι k) :
    axes (fun i => (a i)⁻¹) (axes a P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [axes]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp =>
    have hx : axes a (X i) = C (a i) * X i := eval₂Hom_X' _ _ _
    rw [map_mul,map_mul,hp,hx,axes,map_mul,eval₂Hom_C,eval₂Hom_X',
      ← mul_assoc (C (a i)) (C (a i)⁻¹) (X i),← map_mul,mul_inv_cancel₀ (h i),map_one,one_mul]

private theorem axes_eval (a : ι → k) (x : ι → K) (P : MvPolynomial ι k) :
    aeval x (axes a P) = aeval (fun i => algebraMap k K (a i) * x i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [axes]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp => rw [map_mul,map_mul,hp,axes,eval₂Hom_X',map_mul,aeval_C,aeval_X,
      map_mul,aeval_X]

def curve (w : ι → ℕ) (x : ι → K) := fun i => Polynomial.X^(w i)*Polynomial.C (x i)

def GenericFree (k : Type) [Field k] [Algebra k K] (u : ι → K[X]) :=
  ∀ P : MvPolynomial ι k[X], eval₂Hom (Polynomial.mapRingHom (algebraMap k K)) u P = 0 → P = 0

theorem free_curve [Infinite k] {x : ι → K} (h : AlgebraicIndependent k x) (w : ι → ℕ) :
    GenericFree k (curve w x) := by
  intro P he
  have hz (a : k) (ha : a ≠ 0) : P.map (Polynomial.evalRingHom a) = 0 := by
    let y (i) := algebraMap k K (a^(w i)) * x i
    have hv : aeval y (P.map (Polynomial.evalRingHom a)) = 0 := by
      have hs := congrArg (Polynomial.evalRingHom (algebraMap k K a)) he
      rw [map_eval₂Hom,map_zero] at hs
      rw [aeval_def,MvPolynomial.eval₂_map]
      have hh : (Polynomial.evalRingHom (algebraMap k K a)).comp
          (Polynomial.mapRingHom (algebraMap k K)) =
          (algebraMap k K).comp (Polynomial.evalRingHom a) := by
        ext
        · simp
        simp
      have hv : (fun i => Polynomial.evalRingHom (algebraMap k K a) (curve w x i)) = y := by
        funext i
        simp [curve,y]
        exact mul_comm _ _
      rw [hh,hv] at hs
      exact hs
    have hv' : axes (fun i => a^(w i)) (P.map (Polynomial.evalRingHom a)) = 0 := by
      apply algebraicIndependent_iff_injective_aeval.mp h
      rw [axes_eval,map_zero]
      exact hv
    rw [← axes_inverse (a := fun i => a^(w i)) (fun i => pow_ne_zero _ ha)
      (P.map (Polynomial.evalRingHom a)),hv',map_zero]
  apply MvPolynomial.ext
  intro e
  change P.coeff e = (0 : k[X])
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := k))
  apply Polynomial.funext
  intro a
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X]
  by_cases ha : a = 0
  · rw [ha,zero_mul,zero_mul]
  have he := congrArg (fun p : MvPolynomial ι k => p.coeff e) (hz a ha)
  rw [coeff_map] at he
  rw [Polynomial.eval_zero]
  exact congrArg (a * ·) he

end BeyondBox.PlaneGlobal
