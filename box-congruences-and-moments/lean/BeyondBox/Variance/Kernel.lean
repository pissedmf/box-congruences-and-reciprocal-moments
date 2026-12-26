module

public import BeyondBox.Variance.GridWeight

/-!
# A single separated majorant for the small common divisors
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {N w v Z : ℕ}

def low (Z w v : ℕ) := if w.gcd v ≤ Z then ratio w v else 0

theorem low_nn (Z w v : ℕ) : 0 ≤ low Z w v := by
  unfold low
  split
  · exact ratio_nn w v
  exact le_rfl

theorem majorant (hw : 0 < w) (hv : 0 < v) (Z : ℕ) :
    low Z w v ≤ ∑ d ∈ segmentN Z, d * (root d w * root d v) := by
  have hn (d : ℕ) (_ : d ∈ segmentN Z) : 0 ≤ d * (root d w * root d v) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (root_nn _ _) (root_nn _ _))
  unfold low
  split
  next hh =>
    refine le_trans ?_ (single_le_sum hn (seg.mpr ⟨Nat.gcd_pos_of_pos_left v hw,hh⟩))
    simp only [ratio,root,Nat.gcd_dvd_left,Nat.gcd_dvd_right,↓reduceIte,← mul_div_assoc,mul_one]
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [← mul_self_sqrt (show 0 ≤ ((max w v:ℕ):ℝ) from by positivity)]
    exact mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast le_max_left w v))
      (Real.sqrt_le_sqrt (by exact_mod_cast le_max_right w v)) (by positivity) (by positivity)
  exact sum_nonneg hn

theorem kernel {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hp : ∀ i ∈ s, 0 < f i) (Z : ℕ) :
    ∑ i ∈ s, ∑ j ∈ s, low Z (f i) (f j) ≤
      ∑ d ∈ segmentN Z, d * (∑ i ∈ s, root d (f i)) ^ 2 := by
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj =>
    majorant (hp i hi) (hp j hj) Z).trans ?_
  simp_rw [sum_comm (s:=s) (t:=segmentN Z),← mul_sum,← sum_mul,sq]
  exact le_rfl

theorem gaps_low (N Z : ℕ) :
    ∑ i ∈ index N, ∑ j ∈ index N, low Z (gap i) (gap j) ≤
      64*(N:ℝ)^2*H Z ^ 4 := by
  refine (kernel (fun _ hi => (seg.mp (gap_range hi)).1) Z).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fourth Z) (by positivity : 0 ≤ 64*(N:ℝ)^2))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (seg.mp hd).1
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => root_nn _ _) (gap_weight hp N) 2) (Nat.cast_nonneg d)) ?_
  apply le_of_eq
  field_simp
  ring

theorem gaps (N : ℕ) :
    ∑ i ∈ index N, ∑ j ∈ index N, ratio (gap i) (gap j) ≤
      64*(N:ℝ)^2*H (N^2) ^ 4 := by
  refine le_trans ?_ (gaps_low N (N^2))
  exact sum_le_sum fun i hi => sum_le_sum fun j _ => by
    obtain ⟨hp,hl⟩ := seg.mp (gap_range hi)
    rw [low,ite_eq_left ((Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)).trans hl)]

end Variance

end BeyondBox.Pairs
