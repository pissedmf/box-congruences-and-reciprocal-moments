module

public import BeyondBox.CubicWeights.Hinge

/-!
# An explicit uniform Riemann error for the translated tents
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open CubicFourier

def primitive (B x : ℝ) := (hinge (x+B)^2 + hinge (x-B)^2 - 2*hinge x^2) / (2*B)

theorem primitive_left {B x : ℝ} (hb : 0 < B) (h : x ≤ -B) : primitive B x = 0 := by
  rw [primitive, hinge, hinge, hinge, max_eq_left (by linarith : x+B ≤ 0),
    max_eq_left (by linarith : x-B ≤ 0),max_eq_left (by linarith : x ≤ 0)]
  simp

theorem primitive_right {B x : ℝ} (hb : 0 < B) (h : B ≤ x) : primitive B x = B := by
  rw [primitive, hinge, hinge, hinge, max_eq_right (by linarith : 0 ≤ x+B),
    max_eq_right (by linarith : 0 ≤ x-B),max_eq_right (by linarith : 0 ≤ x)]
  field_simp
  ring

theorem primitive_hinge (x : ℝ) :
    0 ≤ hinge (x+1)^2 - hinge x^2 - 2*hinge x ∧
    hinge (x+1)^2 - hinge x^2 - 2*hinge x ≤ 1 := by
  simp only [hinge,max_def]
  split_ifs <;> constructor <;> nlinarith

theorem primitive_error {B : ℝ} (hb : 0 < B) (x : ℝ) :
    |tent B x - (primitive B (x+1) - primitive B x)| ≤ 2 / B := by
  rw [le_div_iff₀ hb]
  have e := abs_mul (tent B x - (primitive B (x+1) - primitive B x)) B
  rw [abs_of_pos hb] at e
  rw [← e,sub_mul, tent_expand hb, sub_mul, primitive, primitive,
    show x + 1 + B = x+B+1 by ring, show x + 1 - B = x-B+1 by ring]
  have he (t : ℝ) : t / (2 * B) * B = t / 2 := by field_simp
  rw [he,he]
  exact abs_le.mpr (by constructor <;>
    linarith [primitive_hinge (x+B),primitive_hinge (x-B),primitive_hinge x])

variable {r L : ℝ}

theorem sum_tent (hr : 0 < r) (hu : r ≤ 1) (hl : 1 ≤ L) (A : ℝ) :
    |(∑ n ∈ block A L, tent (r * L) (n - A)) - r * L| ≤ 12 / r := by
  have hl' : 0 < L := by linarith
  have hb := mul_pos hr hl'
  have hu' := mul_le_mul_of_nonneg_right hu hl'.le
  let F (n : ℤ) := primitive (r*L) (n - A)
  have e : ∑ n ∈ block A L, (F (n+1) - F n) = r * L := by
    rw [block, telescope (endpoints A hl'.le)]
    unfold F
    rw [primitive_left hb (by linarith [Int.floor_le (A - 3*L)] :
      (⌊A - 3 * L⌋ : ℝ) - A ≤ -(r*L)),
      primitive_right hb (by linarith [Int.le_ceil (A + L)]), sub_zero]
  have h (n : ℤ) : |tent (r * L) (n - A) - (F (n+1) - F n)| ≤ 2 / (r*L) := by
    unfold F
    rw [Int.cast_add, Int.cast_one, show (n : ℝ) + 1 - A = (n : ℝ) - A + 1 by ring]
    exact primitive_error hb _
  conv_lhs => arg 1; rhs; rw [← e]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun n _ => h n)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (block_size A hl) (by positivity)).trans_eq (by field_simp; norm_num)

def mean (A L r : ℝ) := (∑ n ∈ block A L, seq A L r n) / (L : ℂ)

theorem mean_error (hr : 0 < r) (hu : r ≤ 1) (hl : 1 ≤ L) (A : ℝ) :
    ‖mean A L r - (r : ℂ)‖ ≤ 12 / r / L := by
  have h : 0 < L := by linarith
  have h' : (L : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [mean, div_sub' h', mul_comm (L : ℂ) (r : ℂ), norm_div, Complex.norm_real, Real.norm_of_nonneg h.le]
  simp only [seq, ← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (sum_tent hr hu hl A) h.le

theorem mean_le (hr : 0 < r) (hl : 1 ≤ L) (A : ℝ) : ‖mean A L r‖ ≤ 6 := by
  have h : 0 < L := by linarith
  rw [mean,norm_div,Complex.norm_real,Real.norm_of_nonneg h.le,div_le_iff₀ h]
  refine (norm_sum_le_of_le _ (fun n _ => seq_le hr h A n)).trans ?_
  simpa using block_size A hl

end BeyondBox.CubicWeights
