module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Strict positivity of the weighted sieve main term
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real

/-- Sifting and marking exponents, as fractions of the distribution level. -/
def ρ : ℝ := 17/40

def β : ℝ := 7/10

def c₀ : ℝ := 149/200

theorem c₀_bound : 0 < c₀ ∧ c₀ < 1 := by norm_num [c₀]

/-- Three terms already suffice on the lower branch. -/
theorem lower_branch : 2251/10000 < c₀ * log (1/ρ - 1) := by
  have h := Real.sum_range_le_log_div (x := 3/20) (by norm_num) (by norm_num) 3
  norm_num [sum_range_succ] at h
  norm_num [c₀, ρ]
  linarith

theorem integral_bound : log (β/ρ) + (1/β - 1) * log ((1-β)/(1-ρ)) < 2202/10000 := by
  have h₁ := Real.log_div_le_sum_range_add (x := 11/45) (by norm_num) (by norm_num) 4
  have h₂ := Real.sum_range_le_log_div (x := 11/35) (by norm_num) (by norm_num) 4
  norm_num [sum_range_succ] at h₁ h₂
  norm_num [β, ρ]
  rw [show (12:ℝ)/23 = (23/12)⁻¹ by norm_num, Real.log_inv]
  linarith

/-- A quantitative margin after allowing a small error on each sieve branch. -/
theorem margin : 1/300 ≤ c₀ * (log (1/ρ - 1) - 1/1000) -
    (1 + 1/1000) * (2202/10000 + 1/10000) := by
  have h := lower_branch
  unfold c₀ at *
  linarith

end BeyondBox.SparseSieve
