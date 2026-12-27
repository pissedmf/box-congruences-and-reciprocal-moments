module

public import BeyondBox.PlaneEstimate.Base
public import BeyondBox.ExpansionReduction.Intersection
public import BeyondBox.Mixed.Descent

/-!
# Bivariate equations in the osculation coordinates
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate

open scoped Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L]

abbrev MV (K : Type) [CommRing K] := MvPolynomial (Fin 2) K

def inner : K[X] →+* MV K := eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)

def convertEq : K[X][Y] →+* MV K := eval₂RingHom inner (MvPolynomial.X 0)

@[simp] theorem inner_C (a : K) : inner (C a) = MvPolynomial.C a := by simp [inner]
@[simp] theorem inner_X : inner (X : K[X]) = MvPolynomial.X 1 := by simp [inner]
@[simp] theorem convert_C (P : K[X]) : convertEq (C P) = inner P := by simp [convertEq]
@[simp] theorem convert_X : convertEq (X : K[X][Y]) = MvPolynomial.X 0 := by simp [convertEq]

theorem inner_eval (P : K[X]) (z : Fin 2 → K) :
    MvPolynomial.eval z (inner P) = P.eval (z 1) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,eval_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem convert_value (F : K[X][Y]) (z : Fin 2 → K) :
    MvPolynomial.eval z (convertEq F) = value F (z 0) (z 1) := by
  rw [← sectionAt_eval]
  unfold sectionAt
  induction F using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,Polynomial.map_add,eval_add]
  | monomial n P => simp [← C_mul_X_pow_eq_monomial,inner_eval]

theorem inner_along (P : K[X]) (u : Fin 2 → K[X]) :
    MvPolynomial.aeval u (inner P) = P.comp (u 1) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_comp]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

theorem convert_along (F : K[X][Y]) (u : Fin 2 → K[X]) :
    MvPolynomial.aeval u (convertEq F) = along (u 0) (u 1) F := by
  induction F using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add]
  | monomial n P => simp [← C_mul_X_pow_eq_monomial,inner_along]

theorem inner_map (φ : K →+* L) (P : K[X]) :
    (inner P).map φ = inner (P.map φ) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp

theorem convert_map (φ : K →+* L) (F : K[X][Y]) :
    (convertEq F).map φ = convertEq (F.map (mapRingHom φ)) := by
  induction F using Polynomial.induction_on' with
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,Polynomial.map_add,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [inner_map]

theorem inner_degree (P : K[X]) : (inner P).totalDegree ≤ P.natDegree := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [map_mul,map_pow,inner_C,inner_X]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X_pow,zero_add]
    exact Nat.le_of_lt_succ (mem_range.mp hi))

theorem convert_degree {F : K[X][Y]} {d : ℕ} (h : BoxDeg F d) :
    (convertEq F).totalDegree ≤ d+d := by
  rw [F.as_sum_range_C_mul_X_pow,map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [map_mul,map_pow,convert_C,convert_X]
  refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
    ((inner_degree _).trans ((coeff_degree _ _).trans h.2)) ?_)
  rw [MvPolynomial.totalDegree_X_pow]
  exact (Nat.le_of_lt_succ (mem_range.mp hi)).trans h.1

theorem inner_derivative (P : K[X]) :
    MvPolynomial.pderiv 0 (inner P) = 0 := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add _ _ ha hb => simp only [map_add,ha,hb,add_zero]
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,MvPolynomial.pderiv_mul,h,inner_X,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),zero_mul,mul_zero,add_zero]

theorem convert_derivative (F : K[X][Y]) :
    MvPolynomial.pderiv 0 (convertEq F) = convertEq (derivative F) := by
  induction F using Polynomial.induction_on with
  | C P => simp [inner_derivative]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,map_mul,MvPolynomial.pderiv_mul,h]
    conv_rhs => rw [derivative_mul,derivative_X,mul_one,map_add,map_mul convertEq]
    rw [convert_X,MvPolynomial.pderiv_X_self,mul_one]

end BeyondBox.PlaneEstimate
