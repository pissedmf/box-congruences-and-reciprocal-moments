module

public import BeyondBox.SiftTuples.Lists
public import BeyondBox.SiftTuples.Sieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An explicit upper bound for a family of reserve lists
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real

theorem listShare_nonneg (K n : ℕ) : 0 ≤ listShare K n := by
  unfold listShare
  positivity

theorem listShare_upper {K : ℕ} (hk : 0 < K) (n : ℕ) :
    listShare K n ≤ (1/2:ℝ)^n * (1 + (n:ℝ))^(K-1) := by
  have ht := truncation_cost (range n) (show (0:ℝ) ≤ 1 by norm_num) (K-1)
  have hF : ((range n).powerset.filter fun T => T.card ≤ K-1) = allowed (range n) K := by
    ext T
    simp only [allowed, mem_filter]
    exact and_congr Iff.rfl (by omega)
  rw [hF] at ht
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, allowed_card,
    Nat.cast_sum, card_range, one_mul] at ht
  exact mul_le_mul_of_nonneg_left ht (by positivity)

variable {ρ : Type*} [Fintype ρ]

theorem reserve_bound {K : ℕ} (hk : 0 < K) (J : ρ → ℕ) :
    (∏ r, listShare K (J r)) ≤
      (1 + ((∑ r, J r : ℕ) : ℝ)) ^ (Fintype.card ρ * (K-1)) / (2:ℝ) ^ (∑ r, J r) := by
  let m := ∑ r, J r
  have hu (r : ρ) : listShare K (J r) ≤ (1/2:ℝ)^(J r) * (1 + (m:ℝ))^(K-1) := by
    have h : J r ≤ m := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)
    exact (listShare_upper hk _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (by exact_mod_cast h)) _)
      (by positivity))
  refine (prod_le_prod₀ (s := univ) (fun _ _ => listShare_nonneg _ _)
    (fun r _ => hu r)).trans_eq ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, ← pow_mul,
    Nat.mul_comm (K-1), one_div, inv_pow, mul_comm, ← div_eq_mul_inv]

theorem reserve_log_saving {K : ℕ} (hk : 0 < K) (J : ρ → ℕ) {L γ : ℝ} (hL : 0 < L)
    (h : ((Fintype.card ρ * (K-1) : ℕ) : ℝ) * log (1 + ((∑ r, J r : ℕ) : ℝ)) +
      γ * log L ≤ ((∑ r, J r : ℕ) : ℝ) * log 2) :
    (∏ r, listShare K (J r)) ≤ L ^ (-γ) := by
  refine (reserve_bound hk J).trans ?_
  have hx := exp_le_exp.mpr (show
    ((Fintype.card ρ * (K-1) : ℕ) : ℝ) * log (1 + ((∑ r, J r : ℕ) : ℝ)) -
      ((∑ r, J r : ℕ) : ℝ) * log 2 ≤ log L * (-γ) by linarith)
  rw [exp_sub, exp_natCast_mul, exp_natCast_mul, exp_log (by positivity : (0:ℝ) < 1 +
    ((∑ r, J r : ℕ) : ℝ)), exp_log (by norm_num : (0:ℝ)<2), ← Real.rpow_def_of_pos hL] at hx
  exact hx

end BeyondBox.SiftTuples
