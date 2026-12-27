module

public import BeyondBox.FieldParameters.Sieve
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The primitive density away from a varying modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open ArithmeticFunction Filter
open scoped Moebius

/-- Outside the modulus, the primitive restrictions are still to be imposed. -/
def factor (q : ℕ) (p : Nat.Primes) : ℝ :=
  if p.val ∣ q then 1 else 1 - 1 / (p.val : ℝ) ^ 2

def coefficient (q h : ℕ) : ℝ :=
  if h.Coprime q then (μ h : ℝ) / (h : ℝ) ^ 2 else 0

def density (q : ℕ) : ℝ := ∑' h, coefficient q h

theorem coefficient_bound (q h : ℕ) : |coefficient q h| ≤ 1 / (h : ℝ) ^ 2 := by
  unfold coefficient
  split
  · rw [abs_div, abs_of_nonneg (sq_nonneg (h : ℝ))]
    exact div_le_div_of_nonneg_right (mobius_abs _) (sq_nonneg _)
  · rw [abs_zero]
    positivity

theorem coefficient_summable (q : ℕ) : Summable (fun h ↦ ‖coefficient q h‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Real.norm_eq_abs] using coefficient_bound q

theorem coefficient_mul (q : ℕ) {i j : ℕ} (h : i.Coprime j) :
    coefficient q (i*j) = coefficient q i * coefficient q j := by
  simp only [coefficient, Nat.coprime_mul_iff_left, isMultiplicative_moebius.2 h,
    Int.cast_mul, Nat.cast_mul, mul_pow]
  split_ifs <;> first | tauto | ring

theorem coefficient_local (q : ℕ) (p : Nat.Primes) :
    (∑' e : ℕ, coefficient q (p.val ^ e)) = factor q p := by
  rw [tsum_eq_sum (s := {0,1})]
  · have h1 : coefficient q 1 = 1 := by simp [coefficient]
    rw [sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), sum_singleton, pow_zero,
      pow_one, h1]
    simp only [coefficient, p.property.coprime_iff_not_dvd, moebius_apply_prime p.property,
      Int.cast_neg, Int.cast_one, factor]
    split_ifs <;> ring
  · intro e he
    simp only [mem_insert, mem_singleton, not_or] at he
    simp [coefficient, moebius_apply_prime_pow p.property he.1, he.2]

theorem density_product (q : ℕ) : HasProd (factor q) (density q) := by
  have hp := EulerProduct.eulerProduct_hasProd (f := coefficient q)
    (by simp [coefficient]) (coefficient_mul q) (coefficient_summable q)
    (by simp [coefficient])
  simp_rw [coefficient_local] at hp
  exact hp

theorem tail_bound (q N : ℕ) (hN : 1 ≤ N) :
    |density q - ∑ h ∈ cuts N, coefficient q h| ≤ 1 / (N : ℝ) := by
  have he : ∑ h ∈ cuts N, coefficient q h = ∑ h ∈ range (N+1), coefficient q h := by
    apply sum_subset
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
    intro i hi he
    have h : i = 0 := by
      simp only [cuts, mem_Icc, not_and] at he
      exact Nat.eq_zero_of_not_pos fun h ↦ he h (Nat.le_of_lt_succ (mem_range.mp hi))
    simp [coefficient, h]
  rw [he, density, ← (coefficient_summable q).of_norm.sum_add_tsum_nat_add (N+1),
    add_sub_cancel_left, ← Real.norm_eq_abs]
  have hs : Summable (fun i : ℕ ↦ ‖coefficient q (i+(N+1))‖) :=
    (coefficient_summable q).comp_injective
      (show Function.Injective (fun i : ℕ ↦ i+(N+1)) by intro i j h; exact Nat.add_right_cancel h)
  refine (norm_tsum_le_tsum_norm (f := fun i : ℕ ↦ coefficient q (i+(N+1))) hs).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun i ↦ norm_nonneg _) fun n ↦ ?_
  let f := fun i : ℕ ↦ 1 / ((N : ℝ) + i)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∑ i ∈ range n, (f i - f (i+1)) := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
      refine (coefficient_bound _ _).trans ?_
      dsimp [f]
      push_cast
      rw [show (i : ℝ) + (N + 1) = N + (i + 1) by ring]
      field_simp
      linarith
    _ = f 0 - f n := sum_range_sub' f n
    _ ≤ _ := by
      simp only [f, Nat.cast_zero, add_zero]
      exact sub_le_self _ (by positivity)

end BeyondBox.FieldParameters
