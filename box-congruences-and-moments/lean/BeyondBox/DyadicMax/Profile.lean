module

public import BeyondBox.DyadicMax.Events
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normalized two-term variance for a dyadic arc grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance

/-- A one-cell block variance profile, with separate parameters for the
power saving in the list scale and the exponent of the arc length. -/
def profile (r q X p : ℝ) : ℝ := X^2 * p + X^(4-r) * p^q

/-- Normalized two-term profile for a grid containing `L` finest cells. -/
def relative (r q X p L : ℝ) : ℝ :=
  X^(-2 : ℝ) * p^(-1 : ℝ) + X^(-r) * p^(q-2) * L^(1-q)

variable {r q X p A L K : ℝ}

/-- Summing a fixed level of cells costs the factor `K^(1-q)` in the second term. -/
theorem profile_scale (hp : 0 < p) (hK : 0 < K) (r q X : ℝ) :
    K * profile r q X (p/K) =
      X^2 * p + X^(4-r) * p^q * K^(1-q) := by
  unfold profile
  rw [Real.div_rpow hp.le hK.le, Real.rpow_sub hK, Real.rpow_one]
  field_simp

theorem profile_normalize (hX : 0 < X) (hp : 0 < p) (r q L : ℝ) :
    (X^2 * p + X^(4-r) * p^q * L^(1-q)) / (X^2 * p)^2 = relative r q X p L := by
  unfold relative
  rw [Real.rpow_sub hX, Real.rpow_sub hp, Real.rpow_neg hX.le, Real.rpow_neg hp.le,
    Real.rpow_neg hX.le, Real.rpow_one]
  norm_num [Real.rpow_ofNat]
  field_simp

/-- For `q ≤ 1`, the finest level bounds the combined cell cost at each level. -/
theorem profile_level (hX : 0 < X) (hp : 0 < p) (hq : q ≤ 1)
    (hK : 0 < K) (hKL : K ≤ L) (r : ℝ) :
    K * profile r q X (p/K) ≤ (X^2 * p)^2 * relative r q X p L := by
  rw [profile_scale hp hK, ← profile_normalize hX hp, mul_div_cancel₀ _ (by positivity)]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hK.le hKL (by linarith)) (by positivity)) _

/-- Explicit normalized bound with the exact number of scales on both axes.
For B08, take `r = 4/κ`, `q = 2/κ`, and `p` the top length of a dyadic band. -/
theorem avg_gridMax_relative {D : ℕ → ℕ → ℝ → ℝ} {a b : ℕ}
    (hD : ∀ n w, Good (D n w)) (hn : ∀ w y, D 0 w y = 0) (hw : ∀ n y, D n 0 y = 0)
    (hX : 0 < X) (hp : 0 < p) (hq : q ≤ 1) (hA : 0 ≤ A)
    (hB : ∀ i ≤ a, ∀ j ≤ b, ∀ l < 2^(b-j),
      ∑ k ∈ range (2^(a-i)), avg (fun y => (rect D i k j l y)^2) ≤
        A * profile r q X (p / 2^(b-j))) :
    avg (gridMax a b D) / (X^2 * p)^2 ≤
      (a+1 : ℝ)^2 * (b+1 : ℝ)^2 * A * relative r q X p (2^b) := by
  rw [div_le_iff₀ (by positivity)]
  have hscale (j : ℕ) (_hj : j ≤ b) :
      2^(b-j) * (A * profile r q X (p / 2^(b-j))) ≤
        A * ((X^2 * p)^2 * relative r q X p (2^b)) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (profile_level hX hp hq (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le b j)) r) hA
  apply (avg_gridMax_uniform hD hn hw hB hscale).trans_eq
  ring

end BeyondBox.DyadicMax
