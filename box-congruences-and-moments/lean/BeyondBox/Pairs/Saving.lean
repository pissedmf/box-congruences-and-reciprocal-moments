module

public import BeyondBox.Pairs.Signs

/-!
# The numerical margin at sixteen frequencies, with room for a uniform error
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

def allowance : ℝ := 1/1000000000

def loss (d : ℕ) : ℝ := if d ≤ 13 then (16-(d:ℝ))*0.693 - 0.0001 else 1.58

theorem gain (d : ℕ) : 0 < loss d ∧ 16.15 ≤ (d:ℝ)-1 + 1.999*loss d := by
  unfold loss
  split
  · have : (d:ℝ) ≤ 13 := by exact_mod_cast (by assumption : d ≤ 13)
    constructor <;> linarith
  have : (14:ℝ) ≤ d := by exact_mod_cast (show 14 ≤ d by omega)
  constructor <;> linarith

theorem log_five : 1.58 ≤ log 5 := by
  have h₁ := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<5/4)
  rw [log_div (by norm_num) (by norm_num),
    show (4:ℝ)=2^2 by norm_num,log_pow] at h₁
  norm_num at h₁
  linarith [log_two_gt_d9]

theorem numerical {u d : ℕ} (h₁ : u ≤ 2^d) (h₂ : u ≤ 12870) :
    (u:ℝ)/65536 + allowance ≤ exp (-loss d) := by
  rw [← log_le_iff_le_exp (by unfold allowance; positivity),loss]
  split
  · rename_i h
    have hh : (u:ℝ) ≤ 2^d := by exact_mod_cast h₁
    have hp : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
    have hm : (u:ℝ)/65536 + allowance ≤ (1.0001:ℝ)*2^d / 2^16 := by
      unfold allowance
      linarith
    refine (log_le_log (by unfold allowance; positivity) hm).trans ?_
    rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_pow]
    have hd : (d:ℝ) ≤ 13 := by exact_mod_cast h
    have hc := mul_le_mul_of_nonneg_left
      (show (0.693:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (show 0 ≤ 16-(d:ℝ) by linarith)
    push_cast
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 1.0001 by norm_num)]
  have hm : (u:ℝ)/65536 + allowance ≤ (5:ℝ)⁻¹ := by
    unfold allowance
    linarith [show (u:ℝ) ≤ 12870 by exact_mod_cast h₂]
  exact (log_le_log (by unfold allowance; positivity) hm).trans
    (by rw [Real.log_inv]; linarith [log_five])

theorem saving {u d n : ℕ} {q x : ℝ} (hu : u ≤ 2^d) (hd : u ≤ 12870)
    (hq : 0 ≤ q) (hn : 1.999*q ≤ n) (hx : |x| ≤ (u:ℝ)/65536 + allowance) :
    |x|^n ≤ exp (q*((d:ℝ)-1-16.15)) := by
  apply (pow_le_pow_left₀ (abs_nonneg _) (hx.trans (numerical hu hd)) n).trans
  rw [← exp_natCast_mul,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hn (gain d).1.le,
    mul_le_mul_of_nonneg_left (gain d).2 hq]

end BeyondBox.Pairs
