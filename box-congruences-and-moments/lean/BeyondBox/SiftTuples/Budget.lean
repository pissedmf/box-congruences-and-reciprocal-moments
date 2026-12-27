module

public import BeyondBox.SiftTuples.Coordinate
public import BeyondBox.SiftTuples.BrunScale

/-!
# Logarithmic saving in the comparison of the marginal laws
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real

theorem density_inverse {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) :
    (density P)⁻¹ ≤ exp (2 * ∑ p ∈ P, 1 / (p:ℝ)) := by
  rw [density, ← prod_inv_distrib, mul_sum, Real.exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · exact fun p h => inv_nonneg.mpr (sub_nonneg.mpr (prime_rate (hp p h)).2)
  · intro p h
    have hr := prime_reciprocal (hp p h)
    have h₀ : 0 < 1 - 1 / (p:ℝ) := by linarith [hr.2]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ h₀]
    nlinarith [mul_le_mul_of_nonneg_left hr.2 hr.1]

def reciprocalMass (P : Finset ℕ) := ∑ p ∈ P, 1 / (p:ℝ)

/-- Scalar conditions on the local interval, tail and sieve order.
All the conditions are on pre-sieve quantities. -/
structure LogBudget (P : Finset ℕ) (b D j : ℕ) (δ s H L A : ℝ) : Prop where
  rounding : log D + j * log (1 + (P.card : ℝ)) + 2 * reciprocalMass P + A * log L ≤ log H
  signedSum : log δ + log b + 3 * reciprocalMass P + A * log L ≤ log H
  truncation : 4 * reciprocalMass P + A * log L ≤ j * log 2
  tail : 6 * reciprocalMass P + A * log L ≤ s * log D

theorem comparison_saving {P : Finset ℕ} {a b D j : ℕ} {δ s H L A : ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hab : a ≤ b) (hb : 0 < b) (hd : 0 < D)
    (hδ : 0 < δ) (hH : 0 < H) (hL : 0 < L) (hvol : b - (a : ℝ) ≤ H)
    (h : LogBudget P b D j δ s H L A) :
    comparisonError P a b D j δ s ≤ 12 * H * L ^ (-A) := by
  let M := reciprocalMass P
  let T := H * L ^ (-A)
  have hr : D * (1 + (P.card:ℝ)) ^ j * exp (2*M) ≤ T := by
    have hx := exp_le_exp.mpr (show
      log D + j * log (1 + (P.card:ℝ)) + 2*M ≤ log H + log L * (-A)
      by linarith [h.rounding])
    rw [exp_add, exp_add, exp_log (by positivity : (0:ℝ)<D), exp_natCast_mul,
      exp_log (by positivity : (0:ℝ)<1+P.card), exp_add, exp_log hH,
      ← Real.rpow_def_of_pos hL] at hx
    exact hx
  have hu : δ * b * (∏ p ∈ P, (1 + 1 / (p:ℝ))) * exp (2*M) ≤ T := by
    have hx := exp_le_exp.mpr (show
      log δ + log b + M + 2*M ≤ log H + log L * (-A) by linarith [h.signedSum])
    rw [exp_add, exp_add, exp_add, exp_log hδ, exp_log (by positivity : (0:ℝ)<b),
      exp_add, exp_log hH, ← Real.rpow_def_of_pos hL] at hx
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum P (f := fun p => 1 / (p:ℝ)) (fun _ => by positivity))
        (by positivity)) (by positivity)) hx
  have hn : 0 ≤ b - (a:ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
  have ht : (b - (a:ℝ)) / 2 * (M ^ j / j.factorial) * exp (2*M) ≤ T/2 := by
    have hM : 0 ≤ M := sum_nonneg fun _ _ => by positivity
    have hx : M ^ j / j.factorial * exp (2*M) ≤ L ^ (-A) := by
      refine (mul_le_mul_of_nonneg_right (factorial_bound hM j)
        (exp_pos _).le).trans ?_
      rw [← exp_add, Real.rpow_def_of_pos hL]
      exact exp_le_exp.mpr (by linarith [h.truncation])
    rw [mul_assoc]
    refine (mul_le_mul (div_le_div_of_nonneg_right hvol (by norm_num : (0:ℝ) ≤ 2))
      hx (by positivity) (by positivity)).trans_eq ?_
    unfold T
    ring
  have htail : (b - (a:ℝ)) * tailBudget P D s ≤ T := by
    have hx : tailBudget P D s ≤ L ^ (-A) := by
      rw [tailBudget, Real.rpow_def_of_pos (by positivity : (0:ℝ)<D), ← exp_sub,
        Real.rpow_def_of_pos hL]
      have hm := h.tail
      unfold reciprocalMass at hm
      exact exp_le_exp.mpr (by linarith)
    exact mul_le_mul hvol hx (by unfold tailBudget; positivity) hH.le
  have he : 0 ≤ atomError P a b D j δ := by unfold atomError; positivity
  have hmain := mul_le_mul_of_nonneg_left (density_inverse hp) he
  rw [← div_eq_mul_inv] at hmain
  have htot : atomError P a b D j δ * exp (2*M) ≤ 5*T/2 := by
    unfold atomError
    unfold M reciprocalMass at *
    linarith
  have hf := hmain.trans htot
  unfold comparisonError
  rw [mul_div_assoc]
  unfold T at *
  linarith

end BeyondBox.SiftTuples
