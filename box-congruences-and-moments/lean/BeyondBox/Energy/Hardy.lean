module

public import BeyondBox.Energy.Weight

/-!
# A telescoping proof of the finite Hardy bound
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {T R N d e f w v b i j k Z : ℕ}

def accum (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ segmentN n, a i

theorem accum_next (a : ℕ → ℝ) (n : ℕ) :
    accum a (n+1) = accum a n + a (n+1) := by
  simp only [accum,segmentN,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,
    Nat.add_sub_cancel,sum_range_succ,add_comm 1]

theorem hardy_step {x y t : ℝ} (h : 0 ≤ t) (hz : t = 0 → y = 0) :
    2*x*((y+x)/(t+1)) + (y+x)^2/(t+1) ≤ 4*x^2+y^2/t := by
  rcases h.eq_or_lt with ht | ht
  · rw [hz ht.symm,← ht]
    nlinarith [sq_nonneg x]
  let z := (y+x)/(t+1)
  have he : z*(t+1) = y+x := div_mul_cancel₀ _ (by positivity)
  have hh : 2*y*z - t*z^2 ≤ y^2/t := by
    rw [le_div_iff₀ ht]
    nlinarith [sq_nonneg (y-t*z)]
  have hl : (y+x)^2/(t+1) = (y+x)*z := by rw [sq,mul_div_assoc]
  rw [hl]
  change 2*x*z + _ ≤ _
  nlinarith [congrArg (fun v => v*z) he,sq_nonneg (2*x-z)]

theorem hardy_sum (a : ℕ → ℝ) (N : ℕ) :
    2*accum (fun i => a i*(accum a i / i)) N + (accum a N)^2/N ≤
      4*accum (fun i => (a i)^2) N := by
  induction N with
  | zero => simp [accum,segmentN]
  | succ n ih =>
    have hh := hardy_step (x:=a (n+1)) (y:=accum a n) (Nat.cast_nonneg (α:=ℝ) n)
      (fun h => by simp [Nat.cast_eq_zero.mp h,accum,segmentN])
    rw [accum_next,accum_next a,accum_next (fun i => (a i)^2),Nat.cast_succ]
    linarith

theorem triangular (a : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ segmentN N, ∑ j ∈ segmentN N, (if j ≤ i then a i*a j/i else 0) ≤
      2*∑ i ∈ segmentN N, (a i)^2 := by
  have he (i : ℕ) (hi : i ∈ segmentN N) :
      (segmentN N).filter (· ≤ i) = segmentN i := by
    ext j
    simp only [mem_filter,seg]
    have := (seg.mp hi).2
    omega
  have hh := hardy_sum a N
  have hp : 0 ≤ (accum a N)^2/N := by positivity
  refine le_trans ?_ (show accum (fun i => a i*(accum a i / i)) N ≤
    2*accum (fun i => (a i)^2) N by linarith)
  unfold accum
  exact sum_le_sum fun i hi => by rw [← sum_filter,he i hi,← sum_div,← mul_sum,mul_div_assoc]

end Variance

end BeyondBox.Pairs
