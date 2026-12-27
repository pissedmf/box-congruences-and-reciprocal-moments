module

public import BeyondBox.LocalTitchmarsh.Multiplicity
public import BeyondBox.LocalTitchmarsh.Kernel
public import Mathlib.NumberTheory.Chebyshev

/-!
# Excision of higher prime powers from every observation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Real
open scoped ArithmeticFunction.vonMangoldt

def primeLog (m : ℕ) : ℝ := if m.Prime then log m else 0

theorem primeLog_nonneg (m : ℕ) : 0 ≤ primeLog m := by
  unfold primeLog
  split
  · exact log_natCast_nonneg _
  · exact le_rfl

theorem excess_eq (m : ℕ) : Λ m - primeLog m = if ¬m.Prime then Λ m else 0 := by
  by_cases h : m.Prime
  · simp [primeLog, h, ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [primeLog, h]

theorem excess_nonneg (m : ℕ) : 0 ≤ Λ m - primeLog m := by
  rw [excess_eq]
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem excess_sum {X : ℕ} (hX : 0 < X) :
    ∑ m ∈ Ioc 0 X, (Λ m - primeLog m) ≤ 2 * √(X : ℝ) * log X := by
  simp only [excess_eq, ← sum_filter]
  have h := Chebyshev.psi_sub_theta_le (x := X) (by exact_mod_cast hX)
  rwa [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h

/-- Full ordered-tuples cost, before taking any supremum over subboxes. -/
theorem higher_prime_powers {κ : Type*} [Fintype κ] {X : ℕ} {s : ℤ}
    (Ω : Finset (κ → ℕ)) (t : ℕ) (hX : 0 < X)
    (hN : ∀ x ∈ Ω, (∏ i, x i) ∈ Ioc 0 X)
    (hY : ∀ x ∈ Ω, shiftedValue s x ∈ Ioc 0 X) :
    (∑ x ∈ Ω, |Λ (shiftedValue s x) - primeLog (shiftedValue s x)|) ≤
      multiplicityBudget (Fintype.card κ) t X * (2 * √(X : ℝ) * log X) := by
  simp only [abs_of_nonneg (excess_nonneg _)]
  exact (lift_nonnegative Ω t hN hY _ excess_nonneg).trans
    (mul_le_mul_of_nonneg_left (excess_sum hX) (multiplicityBudget_nonneg _ _ _))

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A single L¹ estimate for the discarded weight controls every partition.
No bound on the size of the record alphabet is involved. -/
theorem record_stability {K : α → β → ℝ} (hK : ∀ a b, 0 ≤ K a b) (hrow : ∀ a, ∑ b, K a b = 1)
    (μ μ' ν : α → ℝ) :
    |recordNorm K μ ν - recordNorm K μ' ν| ≤ ∑ a, |μ a - μ' a| := by
  unfold recordNorm
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b, ∑ a, |μ a - μ' a| * K a b := by
      apply sum_le_sum
      intro b _
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun a _ => by
        rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (hK a b)]
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_sum, hrow, mul_one]

/-- Both endpoints survive discarding a nonnegative residual weight. -/
theorem remove_excess {K : α → β → ℝ} {F : Finset α} (hK : Success K F)
    {μ μ' ν : α → ℝ} {M E D R : ℝ}
    (hm : |(∑ a, μ a) - (∑ a, ν a)| ≤ E)
    (hn : |recordNorm (fullRecord K F) μ ν - M| ≤ D)
    (hr : ∑ a, |μ a - μ' a| ≤ R) :
    |(∑ a, μ' a) - (∑ a, ν a)| ≤ R + E ∧
    |recordNorm (fullRecord K F) μ' ν - M| ≤ R + D := by
  constructor
  · refine (abs_sub_le _ (∑ a, μ a) _).trans (add_le_add ?_ hm)
    rw [abs_sub_comm, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans hr
  · refine (abs_sub_le _ (recordNorm (fullRecord K F) μ ν) _).trans (add_le_add ?_ hn)
    rw [abs_sub_comm]
    exact (record_stability hK.full_nonneg hK.full_row μ μ' ν).trans hr

end BeyondBox.LocalTitchmarsh
