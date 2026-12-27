module

public import BeyondBox.BilliardLaw.Basic

/-!
# The doubling case of Ford’s divisor estimate
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- Corollary 2 of Ford, with interval multiplier two, taking only the
upper bound on the count. -/
def FordCorollaryTwo : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 1 ≤ y → y ≤ x / 2 →
    let Y := min y (x/y) + 3
    ((intervalDivisors x y).card : ℝ) ≤ C * x /
      ((log Y) ^ c * (log (log Y)) ^ (3 / 2 : ℝ))

/-- In the range used by the billiard law the minimum in Ford's
parameter is attained at y. -/
theorem FordCorollaryTwo.upper (h : FordCorollaryTwo) : FordUpper := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro x y hy hxy
  have hy₀ : 0 < y := by linarith
  have hx : 0 < x := (sq_pos_of_pos hy₀).trans_le hxy
  have hy₁ : 1 < log y := by
    have hl := log_le_log (show 0 < (2 : ℝ) ^ 2 by norm_num)
      (show (2 : ℝ) ^ 2 ≤ y by linarith)
    rw [log_pow] at hl
    push_cast at hl
    linarith [log_two_gt_d9]
  have hy₂ : 0 < log y := zero_lt_one.trans hy₁
  have hy₃ := log_pos hy₁
  have hx' : y ≤ x / 2 := by nlinarith
  have hmin : y ≤ x / y := (le_div_iff₀ hy₀).mpr (by nlinarith)
  have h' := h x y (by linarith) hx'
  dsimp only at h'
  rw [min_eq_left hmin] at h'
  have hu := log_le_log hy₀ (show y ≤ y + 3 by linarith)
  have hv := log_le_log hy₂ hu
  have hu' := hy₂.trans_le hu
  have hd : (log y) ^ c * (log (log y)) ^ (3 / 2 : ℝ) ≤
      (log (y+3)) ^ c * (log (log (y+3))) ^ (3 / 2 : ℝ) :=
    mul_le_mul (rpow_le_rpow hy₂.le hu c_pos.le)
      (rpow_le_rpow hy₃.le hv (by norm_num)) (by positivity) (by positivity)
  refine h'.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans ?_)
  exact le_of_eq (by rw [div_eq_mul_inv, mul_inv, rpow_neg hy₂.le, rpow_neg hy₃.le]; ring)
end BeyondBox.BilliardLaw
