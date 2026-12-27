module

public import BeyondBox.SiftTuples.Sieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sieve truncation at a prescribed logarithmic accuracy
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real

/-- The elementary exponential series suffices to absorb the factorial remainder. -/
theorem factorial_bound {m : ℝ} (hm : 0 ≤ m) (j : ℕ) :
    m ^ j / (j.factorial : ℝ) ≤ exp (2*m - j * log 2) := by
  rw [exp_sub, exp_natCast_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_comm, ← mul_pow]
  exact Real.pow_div_factorial_le_exp (x := 2*m) (by positivity) j

theorem logarithmic_remainder {m L A : ℝ} {j : ℕ} (hm : 0 ≤ m) (hL : 0 < L)
    (hj : 2*m + A*log L ≤ j * log 2) :
    m ^ j / (j.factorial : ℝ) ≤ L ^ (-A) := by
  rw [Real.rpow_def_of_pos hL]
  exact (factorial_bound hm j).trans (Real.exp_le_exp.mpr (by linarith))

/-- The error may be measured against an outer length H even if the tested
subinterval has length h much smaller than H. -/
theorem interval_log_saving {c z h H m L A : ℝ} {j : ℕ}
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hhH : h ≤ H) (hH : 0 < H)
    (hm : 0 ≤ m) (hL : 0 < L)
    (hj : 2*m + A*log L ≤ j * log 2)
    (hzj : log 2 + j * log (1 + c*z) + A*log L ≤ log H) :
    brunError c h z m j ≤ 2 * H * L ^ (-A) := by
  have h₀ : 2 * (1 + c*z)^j ≤ H * L ^ (-A) := by
    have h₁ := Real.exp_le_exp.mpr (show log 2 + j * log (1 + c*z) ≤
        log H + log L * (-A) by linarith)
    rw [exp_add, exp_log (by norm_num : (0:ℝ)<2), exp_natCast_mul,
      exp_log (by positivity : (0:ℝ)<1+c*z), exp_add, exp_log hH] at h₁
    rwa [Real.rpow_def_of_pos hL]
  have h₁ := mul_le_mul hhH (logarithmic_remainder hm hL hj)
    (by positivity) hH.le
  unfold brunError
  linarith

end BeyondBox.SiftTuples
