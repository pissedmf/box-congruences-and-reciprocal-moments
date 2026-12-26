module

public import BeyondBox.Variance.Kernel

/-!
# Boundary statistics at square frequencies
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {N w v : ℕ}

theorem square_low (hw : w ∈ segmentN N) (v : ℕ) :
    ratio (w^2) (v^2) ≤ low N w v := by
  obtain ⟨hp,hl⟩ := seg.mp hw
  have hg := Nat.le_of_dvd hp (Nat.gcd_dvd_left w v)
  have hb : ((w.gcd v):ℝ) ≤ (max w v : ℕ) := by exact_mod_cast hg.trans (le_max_left w v)
  have ht : (0:ℝ) < (max w v : ℕ) := by positivity
  have he : max (w^2) (v^2) = (max w v)^2 := by
    rcases le_total w v with h | h
    · rw [max_eq_right h,max_eq_right (Nat.pow_le_pow_left h _)]
    rw [max_eq_left h,max_eq_left (Nat.pow_le_pow_left h _)]
  rw [low,ite_eq_left (hg.trans hl),ratio,ratio,Nat.pow_gcd_pow,he,Nat.cast_pow,Nat.cast_pow,
    ← div_pow,sq]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one ht).mpr hb)

theorem squares (N : ℕ) :
    ∑ i ∈ segmentN N, ∑ j ∈ segmentN N, ratio (i^2) (j^2) ≤ 4*N*H N := by
  refine (sum_le_sum fun i hi => sum_le_sum fun j _ => square_low hi j).trans ?_
  refine (kernel (f:=id) (fun i hi => (seg.mp hi).1) N).trans ?_
  rw [H,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (seg.mp hd).1
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => root_nn _ _) (roots_grid hp N) 2) (Nat.cast_nonneg d)) ?_
  rw [div_pow,mul_pow,sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp
  ring

end Variance

end BeyondBox.Pairs
