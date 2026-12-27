module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Degree control for the substitution (x,y) = (T,ZT)
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- Substitute the outer variable by Z T and the inner variable by T.
The resulting outer degree records total degree. -/
def scale : K[X][Y] →+* K[X][Y] :=
  eval₂RingHom (mapRingHom C) (C X * X)

theorem scale_const (P : K[X]) : scale (C P) = P.map C := by
  simp [scale]

theorem scale_X : scale (X : K[X][Y]) = C X * X := by
  simp [scale]

theorem scale_comp (P : K[X]) (H : K[X][Y]) :
    scale ((P.map C).comp H) = (P.map C).comp (scale H) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [Polynomial.map_add, add_comp, _root_.map_add, hP, hQ]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
      map_C, map_X, mul_comp, pow_comp, C_comp, X_comp, _root_.map_mul,
      _root_.map_pow, scale_const]

theorem scale_mapped (P : K[X]) :
    scale (P.map C) = (P.map C).comp (C X * X) := by
  simpa only [comp_X, scale_X] using scale_comp P X

private theorem scale_term (P : K[X]) (i n : ℕ) :
    ((scale (C P * X ^ i)).coeff n).natDegree ≤ i := by
  rw [_root_.map_mul, scale_const, _root_.map_pow, scale_X, mul_pow,
    ← _root_.map_pow, ← mul_assoc, coeff_mul_X_pow']
  split
  · rw [mul_comm (P.map C), coeff_C_mul, coeff_map]
    simpa using natDegree_mul_le (p := (X : K[X]) ^ i) (q := C (P.coeff (n-i)))
  · simp

theorem scale_degree {H : K[X][Y]} {d : ℕ} (hH : H.natDegree < d) :
    (scale H).leadingCoeff.natDegree < d := by
  suffices ∀ n, ((scale H).coeff n).natDegree ≤ H.natDegree from
    lt_of_le_of_lt (this _) hH
  intro n
  conv_lhs => rw [H.as_sum_range_C_mul_X_pow, _root_.map_sum, finsetSum_coeff]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (scale_term _ _ _).trans (Nat.le_of_lt_succ (mem_range.mp hi))

/-- An unscaled difference curve with its variables in the inner and outer
positions, respectively. -/
def source (Q : K[X]) (t : K) : K[X][Y] := Q.map C - C Q + C (C t)

theorem scale_source (Q : K[X]) (t : K) :
    scale (source Q t) = (Q.map C).comp (C X * X) - Q.map C + C (C t) := by
  simp only [source, _root_.map_add, _root_.map_sub, scale_mapped, scale_const, map_C]

theorem scale_source_degree {Q : K[X]} (hQ : 0 < Q.natDegree) (t : K) :
    (scale (source Q t)).natDegree = Q.natDegree ∧
    (scale (source Q t)).leadingCoeff = C Q.leadingCoeff * (X ^ Q.natDegree - 1) := by
  have hd : (C X * X : K[X][Y]).natDegree = 1 := natDegree_C_mul_X _ X_ne_zero
  have h1 : ((Q.map C).comp (C X * X)).natDegree = Q.natDegree := by
    rw [natDegree_comp, hd, natDegree_map_eq_of_injective C_injective, mul_one]
  have h2 : (Q.map (C : K →+* K[X])).natDegree = Q.natDegree :=
    natDegree_map_eq_of_injective C_injective Q
  have h₀ : Q ≠ 0 := by intro h; rw [h, natDegree_zero] at hQ; exact lt_irrefl _ hQ
  have hs : (X ^ Q.natDegree - 1 : K[X]) ≠ 0 := by
    intro he
    have hh := congrArg natDegree (sub_eq_zero.mp he)
    rw [natDegree_X_pow,natDegree_one] at hh
    exact hQ.ne' hh
  have hc : (scale (source Q t)).coeff Q.natDegree =
      C Q.leadingCoeff * (X ^ Q.natDegree - 1) := by
    rw [scale_source, coeff_add, coeff_sub, coeff_C, ite_eq_right hQ.ne', add_zero,
      ← show ((Q.map C).comp (C X * X)).leadingCoeff =
        ((Q.map C).comp (C X * X)).coeff Q.natDegree by rw [leadingCoeff,h1],
      leadingCoeff_comp (by rw [hd]; decide), leadingCoeff_map_of_injective C_injective,
      leadingCoeff_mul_X, leadingCoeff_C, h2, coeff_map, coeff_natDegree, mul_sub, mul_one]
  have hle : (scale (source Q t)).natDegree ≤ Q.natDegree := by
    rw [scale_source]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_sub_le _ _).trans (max_le h1.le h2.le)
  have h := natDegree_eq_of_le_of_coeff_ne_zero hle
    (by rw [hc]; exact mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr h₀)) hs)
  exact ⟨h, by rw [leadingCoeff,h,hc]⟩

end BeyondBox.StructuredEnergy
