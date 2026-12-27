module

public import BeyondBox.BilliardLaw.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Basic inequalities for Ford's exponent and the dyadic scale
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

theorem loglog_two_lower : -(41 / 100 : ℝ) < log (log 2) := by
  have h := log_le_log (x := (2 : ℝ) / 3) (by norm_num)
    (y := log 2) (by linarith [log_two_gt_d9])
  rw [log_div (by norm_num) (by norm_num)] at h
  linarith [log_two_gt_d9, log_three_lt_d9]

theorem c_pos : 0 < c := by
  have hp : 0 < log 2 := by positivity
  have h := log_lt_sub_one_of_pos hp (by linarith [log_two_lt_d9])
  unfold c
  exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))

theorem c_lt : c < 29 / 200 := by
  have hp : 0 < log 2 := by positivity
  have h := log_le_log (x := (2 : ℝ) / 3) (by norm_num)
    (y := log 2) (by linarith [log_two_gt_d9])
  rw [log_div (by norm_num) (by norm_num)] at h
  unfold c
  rw [sub_lt_comm, lt_div_iff₀ hp]
  linarith [log_two_gt_d9, log_three_lt_d9]

theorem X_pos (i : ℕ) : 0 < X i := by unfold X; positivity

theorem X_one_le (i : ℕ) : 1 ≤ X i := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

theorem X_log (i : ℕ) : log (X i) = i * log 2 := log_pow _ _

theorem X_mono : Monotone X := fun _ _ h => pow_le_pow_right₀ (by norm_num) h

theorem X_add (i k : ℕ) : X (i + k) = X i * X k := pow_add _ _ _

theorem X_tendsto : Tendsto X atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)

theorem density_pos {i : ℕ} (hi : 2 ≤ i) : 0 < density i := by
  have hi' : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
  have hp := log_pos hi'
  unfold density
  positivity

theorem density_anti {i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) : density j ≤ density i := by
  have hi' : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
  have hp := log_pos hi'
  have hi₀ : (0 : ℝ) < i := by linarith
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have h₁ := rpow_le_rpow_of_nonpos hi₀ hij' (neg_nonpos.mpr c_pos.le)
  have h₂ := rpow_le_rpow_of_nonpos hp (log_le_log hi₀ hij') (by norm_num : -(3/2:ℝ) ≤ 0)
  exact mul_le_mul_of_nonneg h₁ h₂ (by positivity) (by positivity)

theorem binScale_pos {T : ℝ} (hT : 0 < T) (m : ℕ) : 0 < binScale T m := by
  unfold binScale
  positivity

theorem binScale_succ (T : ℝ) (m : ℕ) : binScale T (m + 1) = 2 * binScale T m := by
  unfold binScale
  ring

end BeyondBox.BilliardLaw
