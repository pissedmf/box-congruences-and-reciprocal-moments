module

public import BeyondBox.SiftTuples.Bands
public import BeyondBox.SiftTuples.Budget

/-!
# Controlling the reciprocal sum using the Mertens product alone
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real

theorem logPrimes_prime (u : ℝ) : ∀ p ∈ logPrimes u, p.Prime :=
  fun _ hp => (logPrimes_mem.mp hp).1

theorem logPrimes_max (u : ℝ) : ∀ p ∈ logPrimes u, p ≤ ⌊exp u⌋₊ :=
  fun _ hp => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)

theorem logPrimes_card {u : ℝ} (hu : 1 ≤ u) :
    log (1 + ((logPrimes u).card : ℝ)) ≤ 3 * u := by
  have he : 1 ≤ exp u := one_le_exp (by linarith)
  have hc : (logPrimes u).card ≤ ⌊exp u⌋₊ + 1 :=
    (card_le_card (filter_subset _ _)).trans (card_range _).le
  have hc' : ((logPrimes u).card : ℝ) ≤ (⌊exp u⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  have ht : 1 + ((logPrimes u).card : ℝ) ≤ 3 * exp u := by
    linarith [Nat.floor_le (exp_pos u).le]
  refine (Real.log_le_log (by positivity) ht).trans ?_
  rw [Real.log_mul (by norm_num) (exp_pos _).ne', log_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem density_exp {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) :
    density P ≤ exp (-reciprocalMass P) := by
  rw [reciprocalMass, ← sum_neg_distrib, exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · exact fun p h => sub_nonneg.mpr (prime_rate (hp _ h)).2
  · intro p _
    rw [sub_eq_neg_add]
    exact add_one_le_exp _

/-- Product and reciprocal-sum upper bounds use one input at the same cutoff. -/
theorem reciprocal_of_mertens {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime)
    {C R u : ℝ} (hu : 0 < u) (hC : 0 < C) (hr : R/u ≤ C/2)
    (hm : MertensAt P C R u) :
    exp (reciprocalMass P) ≤ 2 * u / C := by
  have hx : C / 2 ≤ u * density P := by
    unfold density
    linarith [(abs_le.mp hm).1]
  have he := hx.trans (mul_le_mul_of_nonneg_left (density_exp hp) hu.le)
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at he
  rw [le_div_iff₀ hC]
  linarith

theorem reciprocal_log {C R u L : ℝ} (hu : 0 < u) (hC : 0 < C)
    (hr : R/u ≤ C/2) (hm : MertensAt (logPrimes u) C R u)
    (hul : u ≤ L) (hl : 2/C ≤ L) :
    reciprocalMass (logPrimes u) ≤ 2 * log L := by
  have he := reciprocal_of_mertens (logPrimes_prime u) hu hC hr hm
  rw [← exp_le_exp, two_mul, exp_add, exp_log (hu.trans_le hul)]
  refine he.trans ?_
  rw [mul_comm 2 u, mul_div_assoc]
  exact mul_le_mul hul hl (by positivity) (hu.le.trans hul)

end BeyondBox.SiftTuples
