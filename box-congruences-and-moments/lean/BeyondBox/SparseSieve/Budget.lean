module

public import BeyondBox.SparseSieve.Band
public import BeyondBox.SparseSieve.Deletion

/-!
# Exponent bookkeeping for an explicit squarefree lower bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter

/-- The combined lattice and deletion budget, with a fixed slack in each
power. The parameter `B` is a uniform divisor bound. -/
def budget (T H z B W R : ℝ) :=
  3 * (1000 * (H*H + T * (H + 36*B*H))) + deletionLoss T z B W R

theorem budget_bound {L : ℝ} (hL : 0 ≤ L) :
    budget (mag L 8.9) (mag L 8.8) (mag L 7.48) (mag L 0.02)
      (mag L 17.5) (mag L 4.91) ≤ 120000 * mag L 17.75 := by
  have h₁ : mag L 8.8 * mag L 8.8 ≤ mag L 17.75 := by
    rw [mag_mul]; exact mag_mono hL (by norm_num)
  have h₂ : mag L 8.9 * mag L 8.8 ≤ mag L 17.75 := by
    rw [mag_mul]; exact mag_mono hL (by norm_num)
  have h₃ : mag L 8.9 * mag L 0.02 * mag L 8.8 ≤ mag L 17.75 := by
    rw [mag_mul,mag_mul]; exact mag_mono hL (by norm_num)
  have h₄ : mag L 8.9 * mag L 8.9 ^ 2 / mag L 7.48 ^ 2 ≤ mag L 17.75 := by
    rw [mag_sq,mag_sq,mag_mul,mag_div]; exact mag_mono hL (by norm_num)
  have h₅ : mag L 0.02 * mag L 8.9 ^ 2 / mag L 7.48 ≤ mag L 17.75 := by
    rw [mag_sq,mag_mul,mag_div]; exact mag_mono hL (by norm_num)
  have h₆ : mag L 4.91 * mag L 8.9 * mag L 0.02 ≤ mag L 17.75 := by
    rw [mag_mul,mag_mul]; exact mag_mono hL (by norm_num)
  have h₇ : mag L 4.91 * mag L 0.02 ≤ mag L 17.75 := by
    rw [mag_mul]; exact mag_mono hL (by norm_num)
  have h₈ : mag L 0.02 ≤ mag L 17.75 := mag_mono hL (by norm_num)
  have h₉ : mag L 8.9 ≤ mag L 17.75 := mag_mono hL (by norm_num)
  have h₁₀ : mag L 17.5 ≤ mag L 17.75 := mag_mono hL (by norm_num)
  have h₁₁ : mag L 4.91 ≤ mag L 17.75 := mag_mono hL (by norm_num)
  unfold budget deletionLoss
  simp only [div_eq_mul_inv,mul_pow,inv_pow] at h₄ h₅ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,mag_pos L 17.75]

theorem margin_after_losses :
    ∀ᶠ L : ℝ in atTop,
    mag L 17.8 / (10000 * L) +
      budget (mag L 8.9) (mag L 8.8) (mag L 7.48) (mag L 0.02)
        (mag L 17.5) (mag L 4.91) ≤
      mag L 8.9 * mag L 8.9 * 2 / log (mag L 8.8 * mag L 8.8) / 300 := by
  filter_upwards [mag_absorb_linear 1200000000 (show (17.75:ℝ) < 17.8 by norm_num),
    eventually_gt_atTop (0:ℝ)] with L h hL
  have hb := budget_bound hL.le
  have hs : 120000 * mag L 17.75 ≤ mag L 17.8 / (10000 * L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine le_trans (add_le_add le_rfl (hb.trans hs)) ?_
  rw [mag_mul,mag_mul,log_mag,show (8.9:ℝ)+8.9=17.8 by norm_num]
  have hp := mag_pos L 17.8
  field_simp
  linarith

end BeyondBox.SparseSieve
