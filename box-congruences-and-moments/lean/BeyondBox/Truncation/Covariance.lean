module

public import BeyondBox.Truncation.Determinant

/-!
# Separating small common divisors from small reduced multipliers
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {M T R N d e f w v b i j k Z : ℕ} {u p x δ L : ℝ} {a b' : ℤ}

theorem trimmed_covariance (hw : w ∈ segmentN M) (hv : v ∈ segmentN M)
    (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hz : 2*M*(|u|+p) ≤ (Z:ℝ)) (R : ℕ) :
    avg (fun x => trim R w u p x * trim R v u p x) ≤
      p^2 + 3*p*(low Z w v + high M R w v) := by
  have hk := (trim_good R w u p).mul (trim_good R v u p)
  by_cases h : ∃ x, kept R w u p x ∧ kept R v u p x
  · have ha := avg_mono hk (good_joint u p w v) fun x =>
      mul_le_mul (trim_le ..) (trim_le ..) (trim_nn ..) (hit_nn ..)
    have hp := (seg.mp hw).1
    have hq := (seg.mp hv).1
    refine (ha.trans (covariance hp hq u h₀ h₁)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
    by_cases he : w.gcd v ≤ Z
    · rw [low,ite_eq_left he]
      exact le_add_of_nonneg_right (high_nn ..)
    obtain ⟨_,⟨a,ha,hr⟩,b,hb,hs⟩ := h
    have heq := same_fraction hw hv ha hb hz (lt_of_not_ge he)
    refine le_trans ?_ (le_add_of_nonneg_left (low_nn ..))
    have ht := multiplier hq heq.symm hs
    rw [Nat.gcd_comm v w] at ht
    exact reduced hw hq (multiplier hp heq hr) ht
  have he : (fun x => trim R w u p x * trim R v u p x) = fun _ => 0 := by
    ext x
    have := not_and_or.mp (not_exists.mp h x)
    rcases this with hn | hn <;> simp [trim,hn]
  rw [he,avg_const]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (add_nonneg (low_nn ..) (high_nn ..)))

def retained (R N : ℕ) (u p x : ℝ) := ∑ i ∈ index N, trim R (gap i) u p x

theorem retained_good (R N : ℕ) (u p : ℝ) : Good (retained R N u p) :=
  good_sum (F:=fun i => trim R (gap i) u p) fun _ _ => trim_good ..

theorem retained_le (R N : ℕ) (u p x : ℝ) : retained R N u p x ≤ pair N u p x :=
  sum_le_sum fun _ _ => trim_le ..

def loss (R N : ℕ) := (2*N*H (2*N))^2/(R:ℝ)

theorem expected_loss (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hR : 0 < R) (N : ℕ) (u : ℝ) :
    avg (fun x => pair N u p x - retained R N u p x) ≤ p * loss R N := by
  unfold pair totalHits retained
  simp_rw [← sum_sub_distrib]
  change avg (fun x => ∑ i ∈ index N, lost R (gap i) u p x) ≤ _
  rw [avg_sum (F:=fun i => lost R (gap i) u p) (fun _ _ => lost_good ..)]
  refine (sum_le_sum fun i hi => lost_avg h₀ h₁ (seg.mp (gap_range hi)).1 hR u).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (divs_gap N) (by positivity : 0 ≤ p/R)).trans ?_
  exact le_of_eq (by unfold loss; ring)

end Variance

end BeyondBox.Pairs
