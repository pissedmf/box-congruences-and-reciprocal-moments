module

public import BeyondBox.Ordinary.Simultaneous

/-!
# Logarithmic widths on neighbouring sample sizes
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

def cap (j : ℕ) := j^8

theorem cap_pos (hj : 0 < j) : 0 < cap j := pow_pos hj _

theorem cap_estimate (hj : 2 ≤ j) : H (cap j) ≤ 18*log j := by
  have hp : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hh : (1:ℝ) + (cap j:ℝ) ≤ (j:ℝ)^9 := by
    rw [cap,Nat.cast_pow,pow_succ _ 8]
    nlinarith [one_le_pow₀ (show (1:ℝ) ≤ j by linarith) (n:=8),
      mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ (j:ℝ)^8)]
  have he := log_le_log (by positivity) hh
  rw [log_pow] at he
  norm_num at he
  exact (H_le _).trans (by linarith)

theorem cap_fourth (hs : 0 < s) :
    ∀ᶠ j : ℕ in atTop, H (cap j)^4 ≤ 18^4*(j:ℝ)^s := by
  have he := (isLittleO_log_rpow_rpow_atTop 4 hs).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he,eventually_ge_atTop 2]
    with j hj hl
  have ht : 0 < log j := log_pos (by exact_mod_cast hl)
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity),
    show (4:ℝ)=↑(4:ℕ) by norm_num,rpow_natCast] at hj
  have hh := pow_le_pow_left₀ (H_nn _) (cap_estimate hl) 4
  rw [mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hj (by positivity))

theorem sample_log (hg : 1 < γ) (h₂ : γ ≤ 2) (hj : 0 < j)
    (hl : j ≤ m) (hu : m ≤ j+1) : log (size γ m) ≤ 3*j := by
  have ha : 0 < (size γ m:ℝ) := by exact_mod_cast size_pos hg m
  have hb : (size γ m:ℝ) ≤ 2^(j+2) := by
    have hh := (span hg h₂ hl hu).2
    rw [pow_add,mul_comm]
    refine hh.trans ?_
    norm_num
    exact pow_le_pow_left₀ (zero_lt_one.trans hg).le h₂ j
  have ht := log_le_log ha hb
  rw [log_pow] at ht
  push_cast at ht
  have hi : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

end Spectrum

end BeyondBox.Pairs
