module

public import BeyondBox.DivisorPoisson.Rates
public import BeyondBox.DivisorProfile.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Block count and radius inequalities on the dyadic scale
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Filter Real DivisorProfile

namespace Rates

variable {r k : ℕ} {b C : ℝ} (p : Rates r b C)

def depth (k : ℕ) : ℕ := ⌊((k:ℝ) * log 2) / p.A⌋₊

theorem depth_lower (k : ℕ) : p.A * p.depth k ≤ k * log 2 :=
  (le_div_iff₀' p.Apos).mp (Nat.floor_le (div_nonneg
    (mul_nonneg (Nat.cast_nonneg k) (log_nonneg (by norm_num))) p.Apos.le))

theorem depth_upper (k : ℕ) : k * log 2 < p.A * (p.depth k + 1 : ℝ) :=
  (div_lt_iff₀' p.Apos).mp (Nat.lt_floor_add_one _)

theorem depth_atTop : Tendsto p.depth atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((n * p.A) / log 2))] with k hk
  exact Nat.le_floor ((le_div_iff₀ p.Apos).mpr
    ((div_le_iff₀ (log_pos (by norm_num))).mp hk))

theorem radius_lower (k : ℕ) : exp (p.A * p.depth k) ≤ 2^k := by
  simpa only [exp_natCast_mul, exp_log (by norm_num : (0:ℝ)<2)] using
    exp_le_exp.mpr (p.depth_lower k)

theorem radius_upper (k : ℕ) : (2:ℝ)^k ≤ exp (p.A * (p.depth k + 1 : ℝ)) := by
  simpa only [exp_natCast_mul, exp_log (by norm_num : (0:ℝ)<2)] using
    exp_le_exp.mpr (p.depth_upper k).le

theorem threshold_small (j : Fin (p.depth k)) :
    2 * exp (p.A * j.val) < (2:ℝ)^k := by
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right p.sep (exp_pos _)) ?_
  rw [← exp_add]
  refine le_trans (exp_le_exp.mpr ?_) (p.radius_lower k)
  have hj : (j.val:ℝ) + 1 ≤ p.depth k := by exact_mod_cast j.isLt
  have hh := mul_le_mul_of_nonneg_left hj p.Apos.le
  change p.A + _ ≤ _
  linarith

theorem patterns_le (k : ℕ) : (2:ℝ)^p.depth k ≤ 2^k := by
  calc
    _ ≤ exp (p.A * p.depth k) := by
      rw [mul_comm, exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) p.sep.le _
    _ ≤ _ := p.radius_lower k

theorem total_absorption (K : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      K * (1 + (p.depth k : ℝ))^p.m * (K * exp (-20*p.A*p.depth k)) ≤
        (((2:ℝ)^k)^12)⁻¹ := by
  have ht : Tendsto (fun k => 1 + (p.depth k : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop.comp p.depth_atTop)
  let D := K * K * exp (12*p.A)
  filter_upwards [((tendsto_exp_div_pow_atTop p.m).comp ht).eventually (eventually_ge_atTop D),
    p.depth_atTop.eventually (eventually_ge_atTop 1)] with k hk hk'
  let J : ℝ := p.depth k
  have hJ : 1 ≤ J := by unfold J; exact_mod_cast hk'
  have he : D * (1+J)^p.m ≤ exp (1+J) := (le_div_iff₀ (by positivity)).mp hk
  have hu : (k:ℝ) * log 2 ≤ p.A*(J+1) := (p.depth_upper k).le
  calc
    _ = D * (1+J)^p.m * exp (-20*p.A*J - 12*p.A) := by
      change K * (1+J)^p.m * (K * exp (-20*p.A*J)) = _
      rw [exp_sub]
      unfold D
      field_simp
    _ ≤ exp (1+J) * exp (-20*p.A*J - 12*p.A) :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_log (by positivity : 0 < ((2:ℝ)^k)^12),
        ← exp_neg, exp_le_exp, log_pow, log_pow]
      push_cast
      nlinarith [p.Agt]

end Rates

end BeyondBox.DivisorPoisson
