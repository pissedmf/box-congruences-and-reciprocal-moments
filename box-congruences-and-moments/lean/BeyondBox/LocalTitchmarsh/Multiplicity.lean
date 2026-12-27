module

public import BeyondBox.MarkedComparison.Tuples
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise multiplicity by repeated refinement of factorizations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open BeyondBox.MarkedComparison Real

variable {κ : Type*} [Fintype κ] {X n : ℕ}

/-- Iterated squaring replaces an ordered factorisation by a square array at each step.
The dimension at depth t is k^(2^t). -/
theorem multiplicity_power (κ : Type*) [Fintype κ] (t : ℕ)
    (hn : 0 < n) (hnX : n ≤ X) :
    ((factorizations κ n).card : ℝ) ^ (2 ^ t : ℕ) ≤
      X * (1 + log X) ^ (Fintype.card κ ^ (2 ^ t : ℕ)) := by
  induction t generalizing κ with
  | zero =>
    have h := count_hyperbola κ (H := {n}) (X := X) (m := 1)
      (by simpa using hn) (by decide) (by simpa using hnX)
    simpa using h
  | succ t ih =>
    have hs : ((factorizations κ n).card : ℝ) ^ 2 ≤
        (factorizations (κ × κ) n).card := by exact_mod_cast count_square (ι := κ) hn
    have hp := (pow_le_pow_left₀ (sq_nonneg _) hs (2 ^ t : ℕ)).trans (ih (κ × κ))
    rw [Fintype.card_prod, ← sq, ← pow_mul, ← pow_mul, ← pow_succ'] at hp
    exact hp

/-- Taking a 2^t-th root gives arbitrarily small fixed losses in the exponent of X. -/
def multiplicityBudget (k t X : ℕ) : ℝ :=
  ((X : ℝ) * (1 + log X) ^ (k ^ (2 ^ t : ℕ))) ^ (((2 ^ t : ℕ) : ℝ)⁻¹)

theorem multiplicityBudget_nonneg (k t X : ℕ) : 0 ≤ multiplicityBudget k t X :=
  rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg
    (add_nonneg zero_le_one (log_natCast_nonneg _)) _)) _

theorem multiplicity_le (κ : Type*) [Fintype κ] (t : ℕ)
    (hn : 0 < n) (hnX : n ≤ X) :
    ((factorizations κ n).card : ℝ) ≤ multiplicityBudget (Fintype.card κ) t X := by
  have h := rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) _)
    (multiplicity_power κ t hn hnX) (show 0 ≤ ((2 ^ t : ℕ) : ℝ)⁻¹ by positivity)
  rwa [pow_rpow_inv_natCast (Nat.cast_nonneg _) (by positivity)] at h

/-- Use a common upper bound X for the product and the shifted value. -/
def shiftedValue (s : ℤ) (x : κ → ℕ) : ℕ := (((∏ i, x i : ℕ) : ℤ) + s).toNat

/-- A nonnegative weight of the shifted value can be estimated before summing over the
ordered factors, including the distinguished modulus. -/
theorem lift_nonnegative {s : ℤ} (Ω : Finset (κ → ℕ)) (t : ℕ)
    (hN : ∀ x ∈ Ω, (∏ i, x i) ∈ Ioc 0 X)
    (hY : ∀ x ∈ Ω, shiftedValue s x ∈ Ioc 0 X)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    (∑ x ∈ Ω, f (shiftedValue s x)) ≤
      multiplicityBudget (Fintype.card κ) t X * ∑ m ∈ Ioc 0 X, f m := by
  rw [← sum_fiberwise_of_maps_to' hY f, mul_sum]
  refine sum_le_sum fun m hm => ?_
  let U := Ω.filter fun x => shiftedValue s x = m
  have hu : (U.card : ℝ) ≤ multiplicityBudget (Fintype.card κ) t X := by
    rcases U.eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, card_empty, Nat.cast_zero]
      exact multiplicityBudget_nonneg _ _ _
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    obtain ⟨hn, hnX⟩ := mem_Ioc.mp (hN x hx)
    refine le_trans ?_ (multiplicity_le κ t hn hnX)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    rw [mem_factorizations hn]
    have hy' := (mem_filter.mp hy).2
    have hm' := (mem_Ioc.mp hm).1
    unfold shiftedValue at he hy'
    omega
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hu (hf m)

end BeyondBox.LocalTitchmarsh
