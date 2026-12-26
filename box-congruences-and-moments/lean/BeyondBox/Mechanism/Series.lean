module

public import BeyondBox.Mechanism.Shape

/-!
# A convergent double sum over all possible denominators
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Multiplicity

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

open Spectrum Correlation

variable {d e w g q v G : ℕ} {B A : ℝ}

def den (a : ℕ × ℕ) := a.1^2*a.2
def price (a : ℕ × ℕ) := cost a.1 a.2

def zeta (s : ℝ) := ∑' i : ℕ, 1/(i:ℝ)^s

theorem zeta_nn (s : ℝ) : 0 ≤ zeta s := tsum_nonneg fun _ => by positivity

theorem zeta_bound (hs : 1 < s) (N : ℕ) : ∑ i ∈ segmentN N, 1/(i:ℝ)^s ≤ zeta s :=
  (Real.summable_one_div_nat_rpow.mpr hs).sum_le_tsum _ fun _ _ => by positivity

theorem price_id (hg : 0 < g) (hm : 0 < m) (r : ℝ) :
    (den (g,m):ℝ)/(price (g,m))^r =
      (1/(g:ℝ)^(4*r-2))*(1/(m:ℝ)^(3*r-1)) := by
  simp only [den,price,cost,Nat.cast_mul,Nat.cast_pow,mul_rpow (by positivity : 0 ≤ (g:ℝ)^4)
    (by positivity : 0 ≤ (m:ℝ)^3)]
  rw [rpow_sub (by positivity),rpow_sub (by positivity),rpow_two,rpow_one,
    show (4:ℝ)=↑(4:ℕ) by norm_num,show (3:ℝ)=↑(3:ℕ) by norm_num,
    rpow_natCast_mul (by positivity),rpow_natCast_mul (by positivity)]
  simp only [one_div,inv_div,div_mul_div_comm]

def W (r : ℝ) := zeta (4*r-2)*zeta (3*r-1)

theorem W_nn (r : ℝ) : 0 ≤ W r := mul_nonneg (zeta_nn ..) (zeta_nn ..)

theorem price_sum (hr : 3/4 < r) (N : ℕ) :
    ∑ a ∈ boxGrid N, (den a:ℝ)/(price a)^r ≤ W r := by
  rw [boxGrid,sum_product]
  refine le_trans ?_ (mul_le_mul (zeta_bound (by linarith : 1 < 4*r-2) N)
    (zeta_bound (by linarith : 1 < 3*r-1) N) (sum_nonneg fun _ _ => by positivity) (zeta_nn ..))
  rw [sum_mul_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    (price_id (seg.mp hi).1 (seg.mp hj).1 r).le

def band (N : ℕ) (A : ℝ) := (boxGrid N).filter fun a => price a ≤ A

theorem band_pos {a : ℕ × ℕ} (h : a ∈ band N A) : 0 < den a ∧ 0 < price a := by
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp h).1
  have hp := (seg.mp hi).1
  have hq := (seg.mp hj).1
  unfold den price cost
  constructor <;> positivity

theorem band_sum (hr : 3/4 < r) (hA : 0 ≤ A) (N : ℕ) :
    ∑ a ∈ band N A, (den a:ℝ) ≤ W r*A^r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (price_sum hr N)
    (by positivity : 0 ≤ A^r))
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show band N A ⊆ boxGrid N from filter_subset _ _) (fun a _ _ => ?_))
  · refine sum_le_sum fun a ha => ?_
    have h := (band_pos ha).2
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow h.le (mem_filter.mp ha).2 (by linarith))
      (by positivity)
  unfold price cost
  positivity

end Multiplicity

end BeyondBox.Pairs
