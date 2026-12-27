module

public import BeyondBox.BranchFactors.Tame
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Geometric majorants for local loss and repeated-factor moments
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p b ω C : ℝ} {m : ℕ}

/-- The constant in the geometric sum is independent of the prime. -/
def geomCost (b : ℝ) := (1 - (2:ℝ) ^ (b - 1))⁻¹

theorem ratio_lt (hb : b < 1) : (2:ℝ) ^ (b-1) < 1 :=
  rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem geomCost_pos (hb : b < 1) : 0 < geomCost b :=
  inv_pos.mpr (sub_pos.mpr (ratio_lt hb))

/-- Abstract excess, with the depth numbered n+2. -/
def excess (p : ℝ) (loss : ℕ → ℝ) (n : ℕ) :=
  p ^ (-(↑(n+2) : ℝ)) * (p ^ loss (n+2) - 1)

theorem excess_nonneg (hp : 2 ≤ p) {loss : ℕ → ℝ} (hl : ∀ k, 0 ≤ loss k) (n : ℕ) :
    0 ≤ excess p loss n := by
  have h : 1 ≤ p := by linarith
  exact mul_nonneg (rpow_nonneg (by linarith) _) (sub_nonneg.mpr (one_le_rpow h (hl _)))

theorem geometric_depth (hp : 2 ≤ p) (hb : b < 1)
    {loss : ℕ → ℝ} (hl : ∀ k, loss k ≤ b * ↑(k-1)) (n : ℕ) :
    excess p loss n ≤ p ^ (b-2) * ((2:ℝ) ^ (b-1)) ^ n := by
  have hp' : 0 < p := by linarith
  have h : 1 ≤ p := by linarith
  calc
    _ ≤ p ^ (-(↑(n+2) : ℝ)) * p ^ (b * ↑(n+2-1)) :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans
        (rpow_le_rpow_of_exponent_le h (hl _))) (by positivity)
    _ = p ^ (b-2) * (p ^ (b-1)) ^ n := by
      rw [← rpow_mul_natCast hp'.le,← rpow_add hp',← rpow_add hp']
      congr 1
      rw [show n + 2 - 1 = n + 1 by omega]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity)
        (rpow_le_rpow_of_nonpos (by norm_num) hp (by linarith)) _) (by positivity)

theorem sum_excess (hp : 2 ≤ p) (hb : b < 1) {loss : ℕ → ℝ}
    (hl : ∀ k, 0 ≤ loss k) (hu : ∀ k, loss k ≤ b * ↑(k-1)) :
    Summable (excess p loss) ∧
    (∑' n : ℕ, excess p loss n) ≤ p ^ (b-2) * geomCost b := by
  have hgeo := summable_geometric_of_lt_one (by positivity) (ratio_lt hb)
  have hbound := hgeo.mul_left (p ^ (b-2))
  have hle := geometric_depth hp hb hu
  have hs := Summable.of_nonneg_of_le (excess_nonneg hp hl) hle hbound
  refine ⟨hs,(hs.tsum_le_tsum hle hbound).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (ratio_lt hb)]
  rfl

/-- The same geometrical comparison gives the excess contribution to the
local b-moment of K. -/
theorem moment_series (hp : 2 ≤ p) (hb : 0 ≤ b) (h1 : b < 1) :
    Summable (excess p (fun k => b * ↑(k-1))) ∧
    (∑' n : ℕ, excess p (fun k => b * ↑(k-1)) n) ≤ p ^ (b-2) * geomCost b :=
  sum_excess hp h1 (fun _ => by positivity) (fun _ => le_rfl)

/-- Correction in the good-prime integral. -/
def branchSeries (p ω : ℝ) (a : ℕ) (d : ℕ → ℕ) :=
  excess p (fun k => ω * ((a:ℝ) * k - d k))

theorem Pattern.series (c : Pattern m) (hp : 2 ≤ p) (hw : 0 ≤ ω) (hθ : ω * m < 1) :
    Summable (branchSeries p ω c.index c.powerIndex) ∧
    (∑' n : ℕ, branchSeries p ω c.index c.powerIndex n) ≤
      p ^ (ω*m-2) * geomCost (ω*m) := by
  apply sum_excess hp hθ
  · intro k
    exact mul_nonneg hw (sub_nonneg.mpr (by exact_mod_cast c.powerIndex_le k))
  · intro k
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (c.loss_le_real k) hw

theorem Pattern.series_nonneg (c : Pattern m) (hp : 2 ≤ p) (hw : 0 ≤ ω) (n : ℕ) :
    0 ≤ branchSeries p ω c.index c.powerIndex n :=
  excess_nonneg hp (fun k => mul_nonneg hw
    (sub_nonneg.mpr (by exact_mod_cast c.powerIndex_le k))) n

end BeyondBox.BranchFactors
