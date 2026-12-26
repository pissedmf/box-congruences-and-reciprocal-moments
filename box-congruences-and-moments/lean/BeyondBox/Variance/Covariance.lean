module

public import BeyondBox.Variance.Grid

/-!
# Covariance for any position of the arc
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {w v : ℕ} {p : ℝ}

theorem bound (hw : 0 < w) (v : ℕ) (u : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    avg (joint u p w v) ≤ p^2 + 3*p*((w.gcd v:ℝ)/w) := by
  let c := w*p+3*(w.gcd v:ℝ)
  have h := avg_mono (good_sum (s := segmentN w) (F := fun j : ℕ =>
      fun x => joint u p w v (x+j/(w:ℝ))) (fun i _ => (good_joint u p w v).shift _))
    ((good_const c).mul (good_hit u p w)) (by
      intro x
      rw [collapse hw,mul_comm]
      apply mul_le_mul_of_nonneg_right
      · exact sub_le_iff_le_add'.mp (abs_le.mp (grid hw v (u-x*v) h₀ h₁)).2
      unfold hit
      split <;> simp)
  rw [total,avg_mul,avg_hit h₀ h₁ hw] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < w by positivity)
  refine h.trans (le_of_eq ?_)
  unfold c
  field_simp

def ratio (w v : ℕ) : ℝ := (w.gcd v:ℝ)/(max w v:ℕ)

theorem ratio_nn (w v : ℕ) : 0 ≤ ratio w v := by unfold ratio; positivity

theorem covariance (hw : 0 < w) (hv : 0 < v) (u : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    avg (joint u p w v) ≤ p^2 + 3*p*ratio w v := by
  unfold ratio
  rcases le_total v w with h | h
  · rw [max_eq_left h]
    exact bound hw v u h₀ h₁
  rw [max_eq_right h,Nat.gcd_comm,show joint u p w v = joint u p v w from
    funext fun _ => mul_comm _ _]
  exact bound hv w u h₀ h₁

end Variance

end BeyondBox.Pairs
