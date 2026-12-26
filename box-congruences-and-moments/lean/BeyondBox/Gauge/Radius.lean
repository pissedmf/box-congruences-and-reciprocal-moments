module

public import BeyondBox.Gauge.Change

/-!
# Separating the sample size and width in the covering estimate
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

theorem harmonic_log (hN : 2 ≤ N) :
    H (N^2) ≤ 6*log N ∧ H (2*N) ≤ 6*log N := by
  have he : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hh : 1 + ((N^2:ℕ):ℝ) ≤ (N:ℝ)^3 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg (N:ℝ))]
  have hl : H (N^2) ≤ 6*log N := by
    refine (H_le _).trans ?_
    have hv := log_le_log (by positivity) hh
    rw [log_pow] at hv
    push_cast at hv ⊢
    linarith
  exact ⟨hl,(H_mono (show 2*N ≤ N^2 by nlinarith)).trans hl⟩

theorem fee_bound (hD : 0 ≤ D) (hN : 2 ≤ N) (hp : 0 < p) (hl : p ≤ 1)
    (hr : 0 < r) (hu : r ≤ p/(N:ℝ)^2) :
    fee D r ≤ (p/(N:ℝ)^2)^D / (log N)^6 := by
  have he : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have hx : r ≤ (N:ℝ)⁻¹ :=
    hu.trans (by rw [← one_div,div_le_div_iff₀ (by positivity) hn]; nlinarith)
  have hh := Real.log_pos (by linarith : (1:ℝ) < N)
  have ht := log_le_log hr hx
  rw [log_inv] at ht
  exact (div_le_div_of_nonneg_right (rpow_le_rpow hr.le hu hD)
    (by positivity : 0 ≤ (-log r)^6)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hh.le (by linarith) _))

def C₀ (δ : ℝ) := 65536*6^4/δ^3

theorem fee_calc (hd : 0 < δ) (hp : 0 < p) (hN : 2 ≤ N) (D : ℝ) :
    2/(δ*p/8/N^2)*(4096*(6*log N)^4/(δ^2*N^2*p)) * ((p/N^2)^D / (log N)^6) =
      C₀ δ / (log N)^2 / (((N:ℝ)^2)^D) * (p⁻¹)^(2-D) := by
  have he : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have ht := log_pos (by linarith : (1:ℝ) < N)
  rw [C₀,div_rpow hp.le (by positivity),inv_rpow hp.le,rpow_sub hp,rpow_two]
  have h₁ := rpow_pos_of_pos hp D
  have h₂ := rpow_pos_of_pos (sq_pos_of_pos hn) D
  field_simp
  ring

end Spectrum

end BeyondBox.Pairs
