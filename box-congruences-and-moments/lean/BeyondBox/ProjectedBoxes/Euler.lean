module

public import BeyondBox.ProjectedBoxes.Base
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The Euler factor in the visible-point formula
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

/-- Exclusion of the primes of the modulus in the absolutely convergent sum. -/
def coeff (q d : ℕ) : ℝ :=
  if d.Coprime q then (μ d : ℝ) / (d : ℝ)^2 else 0

def correction (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹

theorem abs_mu (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := d))

theorem abs_coeff (q d : ℕ) : |coeff q d| ≤ ((d : ℝ)^2)⁻¹ := by
  unfold coeff
  split
  · rw [abs_div, abs_of_nonneg (sq_nonneg (d:ℝ)), ← one_div]
    exact div_le_div_of_nonneg_right (abs_mu _) (sq_nonneg _)
  · rw [abs_zero]
    positivity

theorem summable_coeff (q : ℕ) : Summable (coeff q) := by
  refine Summable.of_norm_bounded hasSum_zeta_two.summable fun d => ?_
  rw [Real.norm_eq_abs, one_div]
  exact abs_coeff _ _

private theorem density_inverse (q : ℕ) [NeZero q] :
    ((∏ p ∈ q.primeFactors, (1 - ((p : ℝ)^2)⁻¹)) * (π^2 / 6)) *
      (∑' d, coeff q d) = 1 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have he := DirichletCharacter.LSeries.mul_mu_eq_one (1 : DirichletCharacter ℂ q) hs
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs] at he
  have hl := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
    (N := q) (s := 2) (by norm_num)
  unfold DirichletCharacter.LFunctionTrivChar at hl
  rw [hl, riemannZeta_two] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_tsum, Complex.ofReal_one]
  refine Eq.trans ?_ he
  apply congrArg₂ (· * ·)
  · simp only [Complex.cpow_neg, Complex.cpow_two]
    push_cast
    rfl
  · unfold LSeries
    refine tsum_congr fun d => ?_
    by_cases h : d = 0
    · simp [h, coeff]
    rw [LSeries.term_of_ne_zero h, Complex.cpow_two, Pi.mul_apply]
    by_cases hd : d.Coprime q
    · rw [coeff, ite_eq_left hd, MulChar.one_apply ((ZMod.isUnit_iff_coprime d q).mpr hd), one_mul]
      norm_cast
    · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime d q).mp hd)]
      simp [coeff,hd]

/-- At two, the inverse of the principal Dirichlet series cancels one
factor of Euler's totient formula at each prime of the modulus. -/
theorem density (q : ℕ) [NeZero q] :
    (q.totient : ℝ) / q * (∑' d, coeff q d) = 6 / π^2 * correction q := by
  let P := ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)
  let R := ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹)
  have ht : (q.totient : ℝ) = q * P := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    dsimp [P] at ⊢
    push_cast at h
    exact h
  have hp : (∏ p ∈ q.primeFactors, (1 - ((p : ℝ)^2)⁻¹)) = P * R := by
    dsimp [P,R]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [← inv_pow]
    ring
  have hr : 0 < R := prod_pos fun _ _ => by positivity
  have hc : correction q = R⁻¹ := by simp only [correction, R, one_div, prod_inv_distrib]
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h := density_inverse q
  rw [hp] at h
  rw [ht, mul_div_cancel_left₀ _ hq, hc, ← div_eq_mul_inv]
  apply (eq_div_iff hr.ne').mpr
  apply (eq_div_iff (pow_ne_zero 2 Real.pi_ne_zero)).mpr
  linear_combination 6 * h

end BeyondBox.ProjectedBoxes
