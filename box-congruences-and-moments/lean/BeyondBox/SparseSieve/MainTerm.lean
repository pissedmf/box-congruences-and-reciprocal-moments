module

public import BeyondBox.SparseSieve.Shape

/-!
# The main term at the original cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter MultiplierMoment

variable {L s x y c : ℝ} {q : ℕ}

theorem main_term_exact (h : Shape L x y q) (s c : ℝ) :
    D q (width L x) (width L y) (cutoff L c q) - s*mag L 18 * (x*y) =
      (width L x:ℝ)*width L y/q * ((cutoff L c q:ℝ) - threshold L c * q) +
      (width L x:ℝ)*width L y * (c-s) / mag L 22 +
      ((width L x:ℝ)*width L y - x*y*mag L 40) * s / mag L 22 := by
  have hq : 0 < (q:ℝ) := (mag_pos _ _).trans_le h.qlo
  have he : mag L 40 / mag L 22 = mag L 18 := by rw [mag_div]; norm_num
  rw [D,threshold,← he]
  have hp := mag_pos L 22
  field_simp
  ring

theorem main_term_error (h : Shape L x y q) (hs : 0 < s) (hc : 0 ≤ c) :
    |D q (width L x) (width L y) (cutoff L c q) - s*mag L 18 * (x*y)| ≤
      4 * mag L 0.1 + 4 * |c-s| * mag L 18 + 4 * s * mag L (-2) := by
  have hp := mag_pos L 22
  have hθ : 0 ≤ threshold L c * q := mul_nonneg (div_nonneg hc hp.le) (by positivity)
  have hf : |(cutoff L c q : ℝ) - threshold L c * q| ≤ 1 := by
    rw [cutoff,abs_le]
    constructor <;> linarith [Nat.floor_le hθ,Nat.lt_floor_add_one (threshold L c * q)]
  rw [main_term_exact h]
  refine le_trans (abs_add_le _ _) (add_le_add
    (le_trans (abs_add_le _ _) (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (width L x:ℝ)*width L y/q)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans h.aspect
  · rw [abs_div,abs_mul,abs_of_pos hp,
      abs_of_nonneg (by positivity : 0 ≤ (width L x:ℝ)*width L y)]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      h.volume_upper (abs_nonneg _)) hp.le) ?_
    rw [show mag L 18 = mag L 40 / mag L 22 by rw [mag_div]; norm_num]
    exact le_of_eq (by ring)
  · rw [abs_div,abs_mul,abs_of_pos hp,abs_of_pos hs]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      h.floor_error hs.le) hp.le) ?_
    rw [show mag L (-2) = mag L 20 / mag L 22 by rw [mag_div]; norm_num]
    exact le_of_eq (by ring)

theorem eventual_main (hs : 0 < s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {x y : ℝ} {q : ℕ}, Shape L x y q →
      Sizes L (width L x) (width L y) q (cutoff L s q) ∧
      |D q (width L x) (width L y) (cutoff L s q) - s*mag L 18 * (x*y)| ≤
        ε*mag L 18 := by
  have h₀ : 0 < ε/2 := by positivity
  filter_upwards [scaled_absorb 2 (by positivity : 0 < s/2) (show (17:ℝ)<17.9 by norm_num),
    scaled_absorb 4 h₀ (show (0.1:ℝ)<18 by norm_num),
    scaled_absorb (4*s) h₀ (show (-2:ℝ)<18 by norm_num)] with L h₁ h₂ h₃
  intro x y q h
  refine ⟨h.sizes hs (by linarith) h₁,(main_term_error h hs hs.le).trans ?_⟩
  rw [sub_self,abs_zero,mul_zero,zero_mul]
  linarith only [h₂,h₃]

end BeyondBox.SparseSieve
