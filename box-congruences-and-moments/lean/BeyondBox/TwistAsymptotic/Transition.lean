module

public import BeyondBox.TwistAsymptotic.Scale
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Power savings on both sides of the primitivity split
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The height exponent window and the induced quadratic modulus. -/
theorem transition_window {α₁ α₂ h s : ℝ}
    (ha : 1 / 8 ≤ α₁) (hb : α₂ ≤ 0.1252)
    (hl : 1 / 4 + 2 * α₁ < h) (hu : h < 1 / 4 + 2 * α₂)
    (hs : 0.002 ≤ s) (ht : s ≤ 0.004) :
    0 < 2 + s - 1 / h ∧ 2 + s - 1 / h < 0.007 ∧ 0.228 ≤ (1 - s) / 2 - 0.27 := by
  have hh : 0 < h := by linarith
  have h₁ : 1 / h < 2 := (div_lt_iff₀ hh).2 (by linarith)
  have h₂ : 1.997 < 1 / h := (lt_div_iff₀ hh).2 (by linarith)
  constructor
  · linarith
  · constructor <;> linarith

theorem determinant_transition {H X : ℝ} (hx : 0 < X) (hh : Real.sqrt X < H) :
    H ^ 2 / (H ^ 2 / Real.sqrt X) ^ 2 < 1 := by
  have hs := Real.sqrt_pos.mpr hx
  have hp := hs.trans hh
  rw [div_lt_iff₀ (by positivity), one_mul, div_pow, Real.sq_sqrt hx.le, lt_div_iff₀ hx]
  have hlt : X < H ^ 2 := by nlinarith [Real.sq_sqrt hx.le]
  rw [show (H ^ 2) ^ 2 = H ^ 2 * H ^ 2 by ring]
  exact mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hp)

theorem block_scale {D H J W R : ℝ} (_hd : 0 < D) (hw : 0 < W) (hr : 0 < R)
    (h₁ : W ^ 2 * J = H) (h₂ : R ^ 2 * D = H ^ 3 * J) :
    J * W * H / R = Real.sqrt D ∧ H ^ 2 / (W * R) = Real.sqrt D := by
  have he : H ^ 2 / (W * R) = Real.sqrt D := by
    rw [← Real.sqrt_sq (show 0 ≤ H ^ 2 / (W * R) by positivity)]
    congr 1
    rw [div_pow, div_eq_iff (by positivity)]
    linear_combination -(H ^ 3) * h₁ - W ^ 2 * h₂
  refine ⟨?_, he⟩
  rw [← he, div_eq_div_iff hr.ne' (by positivity)]
  linear_combination H * R * h₁

/-- The scale parameter t denotes H raised to the power 1/1000.
Grouping the candidate prime and the modulus together saves 66 powers
of t in the exceptional range. -/
theorem exceptional_saving {t M R : ℝ}
    (ht : 1 ≤ t) (hm : 0 < M) (hm' : M ≤ t ^ 270) (hr : t ^ 500 ≤ R) :
    let U := t ^ 62 * M ^ 2
    t ^ 66 * (U + U ^ 2 / R) ≤ 2 * (R * M) := by
  have ht' := one_pos.trans_le ht
  have hr' := (pow_pos ht' 500).trans_le hr
  have h₁ : t ^ 128 * M ≤ R := by
    calc
      _ ≤ t ^ 128 * t ^ 270 := mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = t ^ 398 := (pow_add t 128 270).symm
      _ ≤ t ^ 500 := pow_le_pow_right₀ ht (by decide)
      _ ≤ _ := hr
  have h₂ : t ^ 190 * M ^ 3 ≤ R ^ 2 := by
    calc
      _ ≤ t ^ 190 * (t ^ 270) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hm' 3) (by positivity)
      _ = (t ^ 500) ^ 2 := by rw [← pow_mul, ← pow_add, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hr 2
  change t ^ 66 * (t ^ 62 * M ^ 2 + (t ^ 62 * M ^ 2) ^ 2 / R) ≤ _
  calc
    _ = t ^ 128 * M * M + (t ^ 190 * M ^ 3) * M / R := by ring
    _ ≤ R * M + R ^ 2 * M / R := add_le_add (mul_le_mul_of_nonneg_right h₁ hm.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hm.le) hr'.le)
    _ = _ := by field_simp; ring

/-- The large-common-prime estimates have the same power saving
whether the prime divides the gcd exactly or with multiplicity.
Here R₂ stands for R raised to the power 2/3. -/
theorem common_saving {t W R R₂ : ℝ} (ht : 1 ≤ t)
    (hw : 0 < W) (hw' : W ≤ t ^ 500) (hr : 0 < R) (hr' : R ≤ t ^ 504)
    (hr₂ : t ^ 300 ≤ R₂) :
    t ^ 40 * (t ^ 1000 / R₂ + (t ^ 1000) ^ 2 / (t ^ 540 * R)) ≤
      2 * ((t ^ 1000) ^ 2 / (W * R)) := by
  have ht' := one_pos.trans_le ht
  have hr₂' := (pow_pos ht' 300).trans_le hr₂
  have h₁ : t ^ 40 * (W * R) ≤ t ^ 1000 * R₂ := by
    calc
      _ ≤ t ^ 40 * (t ^ 500 * t ^ 504) := by gcongr
      _ = t ^ 1044 := by rw [← pow_add, ← pow_add]
      _ ≤ t ^ 1300 := pow_le_pow_right₀ ht (by decide)
      _ = t ^ 1000 * t ^ 300 := pow_add _ 1000 300
      _ ≤ _ := mul_le_mul_of_nonneg_left hr₂ (by positivity)
  have h₂ : t ^ 40 * W ≤ t ^ 540 := by
    calc
      _ ≤ t ^ 40 * t ^ 500 := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := (pow_add t 40 500).symm
  rw [mul_add, two_mul]
  apply add_le_add
  · rw [← mul_div_assoc, div_le_div_iff₀ hr₂' (by positivity)]
    calc
      _ = t ^ 1000 * (t ^ 40 * (W * R)) := by ring
      _ ≤ t ^ 1000 * (t ^ 1000 * R₂) := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by ring
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = ((t ^ 1000) ^ 2 * R) * (t ^ 40 * W) := by ring
      _ ≤ ((t ^ 1000) ^ 2 * R) * t ^ 540 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = _ := by ring

theorem large_square_saving {t W R : ℝ} (ht : 1 ≤ t) (hw : 0 < W) (hw' : W ≤ t ^ 500)
    (hr : 0 < R) (hr' : R ≤ t ^ 504) :
    t ^ 5 * (1 + (t ^ 1000) ^ 2 / (W * R * t ^ 5)) ≤ 2 * ((t ^ 1000) ^ 2 / (W * R)) := by
  have ht' := one_pos.trans_le ht
  have h : t ^ 5 ≤ (t ^ 1000) ^ 2 / (W * R) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ t ^ 5 * (t ^ 500 * t ^ 504) := by gcongr
      _ = t ^ 1009 := by rw [← pow_add, ← pow_add]
      _ ≤ t ^ 2000 := pow_le_pow_right₀ ht (by decide)
      _ = _ := pow_mul t 1000 2
  rw [mul_add, mul_one, two_mul]
  refine add_le_add h (le_of_eq ?_)
  field_simp

end BeyondBox.TwistAsymptotic
