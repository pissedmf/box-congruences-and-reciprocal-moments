module

public import BeyondBox.Sieve.Size

/-!
# Putting the sieve at the scale of the logarithmic prime bins
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

def L (q : ℝ) := exp (10000*q)
def N (q : ℝ) := exp (L q)
def Y (q : ℝ) := exp (9999*q)

theorem large (h : 0 < δ) :
    ∀ᶠ q : ℝ in atTop, C * q * Y q ≤ δ * L q := by
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (2*C/δ)] with q hq hc
  have hh := (div_le_iff₀ h).mp hc
  have he := pow_div_factorial_le_exp q hq 2
  norm_num at he
  have hp : C*q ≤ δ * exp q := by
    nlinarith [mul_le_mul_of_nonneg_left hh hq,mul_le_mul_of_nonneg_left he h.le]
  have hy : L q = exp q * Y q := by
    rw [Y,L,← exp_add]
    congr 1
    ring
  rw [hy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (exp_pos _).le

theorem eventually_log : Tendsto L atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 10000))

theorem eventually_size : Tendsto N atTop atTop := tendsto_exp_atTop.comp eventually_log

def clock (x : ℝ) := log (log x)/10000

theorem recover {x : ℝ} (hx : 1 < x) : N (clock x) = x := by
  rw [N,L,clock,mul_div_cancel₀ _ (by norm_num),exp_log (log_pos hx),exp_log (by linarith)]

theorem eventually_clock : Tendsto clock atTop atTop :=
  (tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const (by norm_num : (0:ℝ)<10000)

def order (q : ℝ) := 2 * ⌊100000 * q⌋₊

theorem even_order (q) : Even (order q) := even_two_mul _

theorem volume (hq : 0 ≤ q) : (order q:ℝ) ≤ 200000*q := by
  rw [order,Nat.cast_mul,Nat.cast_ofNat]
  linarith [Nat.floor_le (show 0 ≤ 100000 * q by positivity)]

theorem deep {M : ℝ} (hq : 1 ≤ q) (hm : M ≤ 20000*q) :
    3 * M ≤ order q * log 2 := by
  have hl := Nat.lt_floor_add_one (100000*q)
  rw [order,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) ⌊100000*q⌋₊)]

theorem budget (hd : 0 < δ) :
    ∀ᶠ q : ℝ in atTop, 30000 * q * Y q + order q * Y q + 9998*q ≤ δ * L q := by
  filter_upwards [eventually_ge_atTop (0:ℝ),large (C := 240000) hd] with q hq h
  have hY : 1 ≤ Y q := one_le_exp (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right (volume hq) (zero_le_one.trans hY),
    mul_le_mul_of_nonneg_left hY hq]

end Size

end BeyondBox.Pairs
