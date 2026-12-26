module

public import BeyondBox.Variance.Harmonic

/-!
# A fourth power of a harmonic sum from two divisor expansions
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {N d m n : ℕ}

theorem all_divisors (hn : n ∈ segmentN N) : small N n = divs n := by
  unfold small divs
  rw [filter_eq_self.mpr (fun d hd => (Nat.le_of_dvd (seg.mp hn).1
    (Nat.mem_divisors.mp hd).1).trans (seg.mp hn).2)]

theorem divs_harmonic (N : ℕ) : ∑ n ∈ segmentN N, divs n / n ≤ H N ^ 2 := by
  rw [sq]
  refine le_trans ?_ (small_harmonic N N)
  exact sum_le_sum fun n hn => by rw [all_divisors hn]

theorem divs_mean (N : ℕ) : ∑ n ∈ segmentN N, divs n ≤ N * H N := by
  refine le_trans ?_ (small_mean N N)
  exact sum_le_sum fun n hn => (all_divisors hn).ge

theorem fourth (N : ℕ) : ∑ n ∈ segmentN N, (divs n)^2 / n ≤ H N ^ 4 := by
  have he (n : ℕ) : (divs n)^2 / n = ∑ _d ∈ n.divisors, divs n / n := by
    rw [sum_const,nsmul_eq_mul,divs,sq,mul_div_assoc]
  simp_rw [he]
  rw [divisor_sum N (fun _ n => divs n / n)]
  refine le_trans ?_ (show (∑ n ∈ segmentN N, divs n / n)^2 ≤ H N^4 by
    rw [show H N^4 = (H N^2)^2 by ring]
    exact pow_le_pow_left₀ (sum_nonneg fun i _ =>
      div_nonneg (divs_nn i) (by positivity)) (divs_harmonic N) 2)
  rw [sq,sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show segmentN (N/d) ⊆ segmentN N from Icc_subset_Icc le_rfl (Nat.div_le_self _ _))
    (fun i _ _ => mul_nonneg (div_nonneg (divs_nn d) (by positivity))
      (div_nonneg (divs_nn i) (by positivity))))
  refine sum_le_sum fun i _ => ?_
  rw [Nat.cast_mul,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (divs_mul d i) (by positivity)

theorem roots (N : ℕ) : ∑ i ∈ segmentN N, (1:ℝ)/√i ≤ 2*√N := by
  rw [segmentN,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  let f (i : ℕ) := √(i:ℝ)
  have he : 2*√(N:ℝ) = ∑ i ∈ range N, 2*(f (i+1)-f i) := by
    rw [← mul_sum,sum_range_sub f]
    simp [f]
  rw [he]
  refine sum_le_sum fun i _ => ?_
  unfold f
  push_cast
  rw [add_comm 1]
  have hi := Nat.cast_nonneg (α:=ℝ) i
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_sqrt hi,sq_sqrt (by positivity : (0:ℝ) ≤ i + 1),
    sq_nonneg (√((i:ℝ)+1)-√i)]

theorem roots_grid (hd : 0 < d) (N : ℕ) :
    ∑ i ∈ segmentN N, (if d ∣ i then (1:ℝ)/√i else 0) ≤ 2*√N/d := by
  rw [multiples hd N (fun i => 1/√i)]
  have hv := Real.sqrt_le_sqrt (Nat.cast_div_le (m:=N) (n:=d) (α:=ℝ))
  have hh := div_le_div_of_nonneg_right ((roots (N/d)).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))) (sqrt_nonneg _ : 0 ≤ √(d:ℝ))
  rw [sqrt_div (by positivity),← mul_div_assoc,div_div,mul_self_sqrt (by positivity)] at hh
  refine le_trans ?_ hh
  rw [sum_div]
  exact sum_le_sum fun i _ => by
    rw [Nat.cast_mul,sqrt_mul (by positivity),div_mul_eq_div_div_swap]

end Variance

end BeyondBox.Pairs
