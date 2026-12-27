module

public import BeyondBox.BranchFactors.Reduced

/-!
# Auxiliary modulus and exponents for the diagonal comparison
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.BranchFactors

variable {ε B H Y D : ℝ} {s d m : ℕ} {τ : Type*}

def scale (D ε H Y : ℝ) := D * H ^ (ε/2) * max 1 (H^2 / Y)

theorem scale_lower (hD : 1 ≤ D) (_he : 0 < ε) (hh : 1 ≤ H) :
    D * H ^ (ε/2) ≤ scale D ε H Y :=
  le_mul_of_one_le_right (mul_nonneg (by linarith) (rpow_nonneg (by linarith) _))
    (le_max_left _ _)

theorem scale_one (hD : 1 ≤ D) (he : 0 < ε) (hh : 1 ≤ H) :
    D ≤ scale D ε H Y :=
  le_trans (le_mul_of_one_le_right (by linarith : 0 ≤ D)
    (one_le_rpow hh (half_pos he).le)) (scale_lower hD he hh)

theorem scale_upper (hD : 1 ≤ D) (he : 0 < ε) (hh : 1 ≤ H) (hy : 1 ≤ Y) :
    (⌈scale D ε H Y⌉₊ : ℝ) ≤ (2 * D) * (H ^ ε * (1 + H^2/Y)) := by
  have hp : 0 < H := by linarith
  have h₁ : 1 ≤ scale D ε H Y := hD.trans (scale_one hD he hh)
  refine le_trans (Nat.ceil_lt_add_one (by linarith : 0 ≤ scale D ε H Y)).le ?_
  calc
    _ ≤ 2 * scale D ε H Y := by linarith
    _ ≤ 2 * (D * H ^ ε * (1 + H^2/Y)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hh (by linarith)) (by linarith))
        (max_le (le_add_of_nonneg_right (div_nonneg (sq_nonneg H) (by linarith)))
          (le_add_of_nonneg_left zero_le_one))
        (zero_le_one.trans (le_max_left _ _))
        (mul_nonneg (by linarith) (by positivity))
    _ = _ := by ring

theorem prime_room (A : Reduced τ) (hh : 1 ≤ H) (he : 0 < ε) (hD : 1 ≤ D)
    (hc : A.C * 2 ^ A.r < D) (hd : (A.r : ℝ) < (ε/2) * d)
    (ht : scale D ε H Y ≤ m) (t : τ) (hu : A.h t < 2 * H) : A.F t < m ^ d := by
  have hp : 0 < H := by linarith
  have hdp : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    simp [this] at hd
    exact (Nat.cast_nonneg _).not_gt hd
  have hb : D * H ^ (ε/2) ≤ m := (scale_lower hD he hh).trans ht
  have hD' : 0 < D := by linarith
  have hP : (A.F t : ℝ) < (m:ℝ)^d := by
    calc
      _ ≤ A.C * (2 * H) ^ A.r := (A.growth t).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (A.h_pos t).le hu.le _) A.C_pos.le)
      _ = (A.C * 2 ^ A.r) * H ^ A.r := by rw [mul_pow,mul_assoc]
      _ < D * H ^ A.r := mul_lt_mul_of_pos_right hc (by positivity)
      _ ≤ D ^ d * (H ^ (ε / 2)) ^ d := by
        apply mul_le_mul
        · simpa using pow_le_pow_right₀ hD (show 1 ≤ d from hdp)
        · rw [← rpow_natCast H A.r,← rpow_mul_natCast hp.le]
          exact rpow_le_rpow_of_exponent_le hh hd.le
        · positivity
        · positivity
      _ = (D * H ^ (ε/2)) ^ d := (mul_pow _ _ _).symm
      _ ≤ (m:ℝ)^d := pow_le_pow_left₀ (by positivity) hb _
  exact_mod_cast hP

theorem comparison_gap (hs : 3 ≤ s) (hex : 4 + s * (ε/8) ≤ (s - 2 : ℝ) * (ε/2))
    (hh : 1 ≤ H) (hy : 1 ≤ Y) (hD : 1 ≤ D)
    (hc : (s : ℝ) * ((2 + ε/8) * log 2) + B < (s - 2 : ℝ) * log D)
    {p : ℕ} (hp : scale D ε H Y < p) :
    (s : ℝ) * ((2 + ε/8) * log (2*H) - log Y) + B < ((s : ℝ) - 2) * log p := by
  have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
  have hpH : 0 < H := by linarith
  have hpY : 0 < Y := by linarith
  have hpD : 0 < D := by linarith
  let Z := max 1 (H^2/Y)
  have hz : 1 ≤ Z := le_max_left _ _
  have hz₀ : 0 < Z := by linarith
  have hl : log (H^2/Y) ≤ log Z :=
    log_le_log (by positivity) (le_max_right _ _)
  have hu : log Z ≤ log (H^2) :=
    log_le_log hz₀ (max_le (one_le_pow₀ hh) (div_le_self (by positivity) hy))
  rw [log_div (by positivity) hpY.ne',log_pow] at hl
  rw [log_pow] at hu
  norm_num at hl hu
  have hu' := mul_le_mul_of_nonneg_right hex (log_nonneg hh)
  have hp' : log (D * H ^ (ε/2) * Z) ≤ log p := log_le_log (by positivity) hp.le
  rw [log_mul (by positivity) hz₀.ne',log_mul hpD.ne' (by positivity),log_rpow hpH] at hp'
  rw [log_mul (by norm_num) hpH.ne']
  linarith only [hc,hu,hu',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg s),
    mul_le_mul_of_nonneg_left hp' (by linarith : 0 ≤ (s:ℝ)-2)]

end BeyondBox.BranchFactors
