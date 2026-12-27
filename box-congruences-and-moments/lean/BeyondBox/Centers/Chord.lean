module

public import BeyondBox.Centers.Moments
public import BeyondBox.Vendor.Interval

/-!
# The chord estimate for a geometric progression
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

def e (x : ℝ) : ℂ := Real.fourierChar x

@[simp] theorem e_norm (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,AddChar.map_add_eq_mul,Circle.coe_mul]

theorem e_mul (x : ℝ) (n : ℕ) : e (x*n) = e x ^ n := by
  rw [e,e,mul_comm x,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow,Circle.coe_pow]

theorem chord_aux (hx : |x| ≤ 1/2) : 4*|x| ≤ ‖e x - 1‖ := by
  rw [e,Real.fourierChar_apply,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),show 2*π*x/2=π*x by ring]
  have hs := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg x))
    (by nlinarith [Real.pi_pos] : π*|x| ≤ π/2)
  rw [show 2/π*(π*|x|)=2*|x| by field_simp] at hs
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h] at hs ⊢
    linarith [le_abs_self (sin (π*x))]
  rw [abs_of_nonpos h,mul_neg π,Real.sin_neg] at hs
  rw [abs_of_nonpos h]
  linarith [neg_le_abs (sin (π*x))]

theorem chord (x : ℝ) : 4*|x-round x| ≤ ‖e x - 1‖ := by
  have h := chord_aux (abs_sub_round x)
  have he : e (x-round x) = e x := by
    rw [e,e,AddChar.map_sub_eq_div,show Real.fourierChar ((round x):ℝ) = 1 from
      Circle.exp_two_pi_mul_int _,div_one]
  rwa [he] at h

theorem geom_bound (x : ℝ) (n : ℕ) :
    2*‖∑ i ∈ range n, e (x*i)‖*|x-round x| ≤ 1 := by
  simp_rw [e_mul]
  have h := mul_le_mul_of_nonneg_left (chord x) (norm_nonneg (∑ i ∈ range n, e x ^ i))
  rw [← norm_mul,geom_sum_mul] at h
  have hp := norm_sub_le (e x ^ n) 1
  rw [norm_pow,e_norm,one_pow,norm_one] at hp
  linarith

end Centers

end BeyondBox.Pairs
