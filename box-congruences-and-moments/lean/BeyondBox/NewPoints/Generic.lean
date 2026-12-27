module

public import BeyondBox.NewPoints.Sextic
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Geometric irreducibility of the degree-six pencil
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.NewPoints.Sextic

variable {K : Type} [Field K]

/-- The same equation with the parameter as the outer variable. -/
def parameter (K : Type) [Field K] : K[X][X] :=
  C (F (0:K)) + C (-(q^2 : K[X])) * X^2

theorem coeff_zero : (parameter K).coeff 0 = F (0:K) := by
  rw [parameter, coeff_add, coeff_C_mul_X_pow]
  norm_num

theorem coeff_one : (parameter K).coeff 1 = 0 := by
  rw [parameter, coeff_add, coeff_C_mul_X_pow]
  norm_num

theorem coeff_two : (parameter K).coeff 2 = -(q^2 : K[X]) := by
  rw [parameter, coeff_add, coeff_C_mul_X_pow]
  norm_num

theorem parameter_degree : (parameter K).natDegree = 2 := by
  have hq : (q : K[X]) ≠ 0 := by
    simpa using (quadratic (0:K)).1.ne_zero
  have hd : (C (-(q^2 : K[X])) * X^2).natDegree = 2 := by
    rw [natDegree_C_mul (neg_ne_zero.mpr (pow_ne_zero _ hq)),natDegree_X_pow]
  unfold parameter
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C,hd]; decide),hd]

theorem parameter_coprime : IsCoprime (F (0:K)) (-(q^2 : K[X])) := by
  apply (IsCoprime.neg_right_iff _ _).mpr
  apply IsCoprime.pow_right
  apply (isUnit_resultant_iff_isCoprime (data (0:K)).1).mp
  have e := res_quadratic (0:K) 0
  rw [show q-C (0:K) = q by simp] at e
  rw [e]
  norm_num

theorem parameter_primitive : (parameter K).IsPrimitive := by
  intro d hd
  rw [C_dvd_iff_dvd_coeff] at hd
  exact parameter_coprime.isUnit_of_dvd'
    (by simpa only [coeff_zero] using hd 0) (by simpa only [coeff_two] using hd 2)

variable [CharZero K]

/-- Any irreducible factor of the separable constant coefficient
is an Eisenstein prime. The leading coefficient is coprime to it. -/
theorem parameter_irreducible : Irreducible (parameter K) := by
  have hu : ¬ IsUnit (F (0:K)) := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    rw [(data _).2] at this
    contradiction
  obtain ⟨p,hp,hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu (data (0:K)).1.ne_zero
  have hi : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have hd : (parameter K).degree = 2 := by
    have hn : parameter K ≠ 0 := fun h =>
      (data (0:K)).1.ne_zero (by rw [← coeff_zero,h]; simp)
    rw [degree_eq_natDegree hn,parameter_degree]
    norm_num
  refine irreducible_of_eisenstein_criterion hi ?_ ?_ ?_ ?_ parameter_primitive
  · rw [leadingCoeff,parameter_degree,coeff_two,Ideal.mem_span_singleton]
    exact fun h => hp.not_isUnit (parameter_coprime.isUnit_of_dvd' hpd h)
  · intro n hn
    rw [hd] at hn
    have h : n < 2 := by exact_mod_cast hn
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rwa [coeff_zero,Ideal.mem_span_singleton]
    rw [coeff_one]
    exact Ideal.zero_mem _
  · rw [hd]; norm_num
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,coeff_zero,pow_two]
    exact fun h => hp.not_isUnit (separable.squarefree p h)

omit [CharZero K] in
theorem exchanged :
    (Bivariate.swap (parameter K)).map (algebraMap K[X] (RatFunc K)) =
      F (RatFunc.X : RatFunc K) := by
  simp only [parameter,_root_.map_add,_root_.map_mul,_root_.map_pow,
    Bivariate.swap_C,Bivariate.swap_Y]
  simp only [F,q,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_neg,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_one,Polynomial.map_zero,_root_.map_zero,_root_.map_sub,
    _root_.map_one,_root_.map_pow,RatFunc.algebraMap_X]
  ring

/-- The generic fibre is irreducible over the rational function field
over every characteristic zero field, including an algebraic closure. -/
theorem irreducible :
    Irreducible (F (RatFunc.X : RatFunc K)) := by
  have h : Irreducible (Bivariate.swap (parameter K)) := by
    rw [MulEquiv.irreducible_iff]
    exact parameter_irreducible
  have hn : (Bivariate.swap (parameter K)).natDegree ≠ 0 := by
    intro hz
    have ht := natDegree_map_le (f := algebraMap K[X] (RatFunc K))
      (p := Bivariate.swap (parameter K))
    rw [exchanged,(data _).2,hz] at ht
    contradiction
  rw [← exchanged]
  exact (h.isPrimitive hn).irreducible_iff_irreducible_map_fraction_map.mp h

end BeyondBox.NewPoints.Sextic
