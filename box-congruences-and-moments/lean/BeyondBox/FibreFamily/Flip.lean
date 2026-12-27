module

public import BeyondBox.FibreFamily.Survival
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Swapping the two coordinates and all equation coefficient indices
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

def flip : Fin 2 ≃ Fin 2 := Equiv.swap 0 1

@[simp] theorem flip_zero : flip 0 = 1 := by simp [flip]

@[simp] theorem flip_one : flip 1 = 0 := by simp [flip]

@[simp] theorem flip_flip (i : Fin 2) : flip (flip i) = i := by simp [flip]

theorem flip_twice (e : Exponent) : (e.mapDomain flip).mapDomain flip = e := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply,Finsupp.mapDomain_equiv_apply]
  simp [flip]

def exchange : Exponent ≃ Exponent where
  toFun e := e.mapDomain flip
  invFun e := e.mapDomain flip
  left_inv := flip_twice
  right_inv := flip_twice

@[simp] theorem exchange_exchange (e : Exponent) : exchange (exchange e) = e := flip_twice e

@[simp] theorem exchange_weight (e : Exponent) : exchange e 0 + exchange e 1 = e 0 + e 1 := by
  change e.mapDomain flip 0 + e.mapDomain flip 1 = _
  rw [Finsupp.mapDomain_equiv_apply,Finsupp.mapDomain_equiv_apply]
  simp [flip,add_comm]

def turn := Equiv.sumCongr flip exchange

@[simp] theorem turn_turn (i : Fin 2 ⊕ Exponent) : turn (turn i) = i := by
  cases i <;> simp [turn]

def Test.turned (P : Test) : Test := MvPolynomial.rename turn P

theorem Test.degree (P : Test) : P.turned.totalDegree = P.totalDegree :=
  MvPolynomial.totalDegree_renameEquiv turn P

theorem Test.twice (P : Test) : P.turned.turned = P := by
  rw [turned,turned,MvPolynomial.rename_rename,
    show (turn ∘ turn) = id from funext turn_turn,MvPolynomial.rename_id]
  rfl

theorem eval_flip {F L : Type} [CommRing F] [CommRing L] (φ : F →+* L)
    (f : Fin 2 → L) (P : Plane F) :
    MvPolynomial.eval₂Hom φ (fun j => f (flip j)) (MvPolynomial.rename flip P) =
      MvPolynomial.eval₂Hom φ f P := by
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_rename]
  simp only [Function.comp_def,flip_flip]

theorem coeff_flip {F : Type} [CommRing F] (P : Plane F) (e : Exponent) :
    (MvPolynomial.rename flip P).coeff e = P.coeff (exchange e) := by
  have h := MvPolynomial.coeff_rename_mapDomain flip flip.injective P (exchange e)
  change (MvPolynomial.rename flip P).coeff (exchange (exchange e)) = _ at h
  rwa [exchange_exchange] at h

theorem numerator_turn {K : Type} [Field K] [Infinite K] (f : Fin 2 ⊕ Exponent → K[X])
    (b : ℕ) (P : Test) : numerator (f ∘ turn) b P = numerator f b P.turned := by
  apply mul_left_cancel₀ (X_ne_zero (R := K))
  apply Polynomial.funext
  intro z
  rw [eval_mul,eval_mul,eval_X]
  by_cases hz : z = 0
  · rw [hz,zero_mul,zero_mul]
  congr 1
  apply (div_left_inj₀ (pow_ne_zero (b*P.totalDegree) hz)).mp
  rw [numerator_evaluation _ _ _ hz,← Test.degree P,numerator_evaluation _ _ _ hz]
  rw [Test.turned,MvPolynomial.coe_eval₂Hom,MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_rename]
  rfl

end BeyondBox.FibreFamily
