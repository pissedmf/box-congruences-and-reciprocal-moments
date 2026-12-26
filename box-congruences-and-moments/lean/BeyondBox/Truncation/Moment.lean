module

public import BeyondBox.Truncation.Covariance

/-!
# A centered second moment at the original mean
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {M T R N d e f w v b i j k Z : ℕ} {u p x δ L : ℝ} {a b' : ℤ}

def expense (R Z N : ℕ) :=
  192*H Z^4 + 96*H (2*N)*H R^4

theorem retained_second (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hz : 2*↑(N^2:ℕ)*(|u|+p) ≤ (Z:ℝ))
    (R : ℕ) :
    avg (fun x => (retained R N u p x)^2) ≤ (P N*p)^2+p*N^2*expense R Z N := by
  have hb := second (F := fun i => trim R (gap i) u p) (s:=index N)
    (fun _ _ => trim_good ..) (D:=fun i j => 3*p*(low Z (gap i) (gap j) +
      high (N^2) R (gap i) (gap j)))
    (fun i hi j hj => trimmed_covariance (gap_range hi) (gap_range hj) h₀ h₁ hz R)
  simp_rw [← mul_sum,sum_add_distrib] at hb
  refine hb.trans (add_le_add_right ?_ _)
  have ha := add_le_add (gaps_low N Z) (large_bound (N^2) R N)
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 3*p)).trans ?_
  exact le_of_eq (by unfold expense; ring)

theorem retained_moment (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hz : 2*↑(N^2:ℕ)*(|u|+p) ≤ (Z:ℝ))
    (hR : 0 < R) :
    moment (retained R N u p) (P N*p) ≤
      p*N^2*expense R Z N + 2*(P N*p)*(p*loss R N) := by
  have h := expected_loss h₀ h₁ hR N u
  have hG : Good (pair N u p) := total_good ..
  rw [avg_sub hG (retained_good ..),pair_avg h₀ h₁] at h
  rw [identity (retained_good ..)]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h (by unfold P; positivity))
  rw [sub_le_iff_le_add']
  exact retained_second h₀ h₁ hz R

def bad (N : ℕ) (u p t : ℝ) := {x : ℝ | t ≤ |pair N u p x - P N*p|}

theorem ordinary_bound (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hd : 0 < δ) (u : ℝ) (N : ℕ) :
    law.real (bad N u p δ) ≤ 192*p*N^2*H (N^2)^4/δ^2 := by
  have hG : Good (pair N u p) := total_good ..
  exact (chebyshev hG hd (m:=P N*p) (fun _ hx => hx)).trans
    (div_le_div_of_nonneg_right (pair_variance h₀ h₁ u N) (by positivity))

end Variance

end BeyondBox.Pairs
