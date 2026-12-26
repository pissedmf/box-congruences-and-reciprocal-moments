module

public import BeyondBox.MetricLaw.Allowance

/-!
# Normalizing the ordinary and trimmed tail bounds
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

def coeff (δ : ℝ) := 10^12/δ^2

theorem coeff_pos (hd : 0 < δ) : 0 < coeff δ := by unfold coeff; positivity

theorem wide (hp : 0 < p) (hp' : p ≤ 1) (hN : 0 < N) (hd : 0 < δ)
    (hj : 0 < j) (hh : H (N^2) ≤ 18*j) (hw : (j:ℝ)^8 ≤ 4*p*N^2) (u : ℝ) :
    law.real (bad N u p (δ*N^2*p)) ≤ coeff δ * (1/(j:ℝ)^4) := by
  refine (ordinary_bound hp.le hp' (by positivity : 0 < δ*N^2*p) u N).trans ?_
  have ht := pow_le_pow_left₀ (H_nn _) hh 4
  unfold coeff
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (j:ℝ)^4)]

theorem trimmed (hN : 0 < N) (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hz : 2*↑(N^2:ℕ)*(|u|+p) ≤ (cap j:ℝ)) (hj : 0 < j) :
    law.real (bad N u p (δ*N^2*p)) ≤
      4*expense (cap j) (cap j) N / (δ^2*N^2*p) +
      40*H (2*N)^2 / (δ^2*(j:ℝ)^8) := by
  refine (thin_bound hp.le hp' (by positivity : 0 < δ*N^2*p) hz (cap_pos hj)).trans ?_
  have he : P N ≤ (N:ℝ)^2 := P_bound N
  have hl : 0 ≤ Variance.loss (cap j) N := by unfold Variance.loss; positivity
  calc
    _ ≤ (p*N^2*expense (cap j) (cap j) N + 2*((N:ℝ)^2*p)*(p*Variance.loss (cap j) N))/
          (δ*N^2*p/2)^2 + p*Variance.loss (cap j) N/(δ*N^2*p/2) := by gcongr
    _ = 4*expense (cap j) (cap j) N / (δ^2*N^2*p) +
        (32+8*δ)*H (2*N)^2 / (δ^2*(j:ℝ)^8) := by
          rw [Variance.loss,cap,Nat.cast_pow]
          field_simp
          ring
    _ ≤ _ := by gcongr; linarith

theorem expense_cap (hj : 0 < j) (hh : H (2*N) ≤ 18*j)
    (he : H (cap j)^4 ≤ 18^4*(j:ℝ)^s) :
    expense (cap j) (cap j) N ≤ 250000000000*(j:ℝ)^(1+s) := by
  have ht : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by positivity
  rw [expense,rpow_add hp,rpow_one]
  have hv := mul_le_mul hh he (by positivity) (by positivity)
  linarith [show 0 ≤ (j:ℝ)^s by positivity,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (j:ℝ)^s)]

end Spectrum

end BeyondBox.Pairs
