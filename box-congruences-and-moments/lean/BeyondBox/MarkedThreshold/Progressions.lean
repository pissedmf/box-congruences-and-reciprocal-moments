module

public import BeyondBox.MarkedThreshold.Offers
public import BeyondBox.MarkedThreshold.Truncation

/-!
# Saving an arbitrary polynomial factor on the designated dyadic pieces
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

theorem base_large {r : ℕ} {T : ℝ} (hr : 0 < r) (hT : 256 ≤ T)
    (h : T^4 ≤ log ((2*r : ℕ):ℝ)) :
    T ≤ log r ∧ 3 * T^2 ≤ log r := by
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at h
  have h₀ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₁ : 0 ≤ T^2 - 4 := by nlinarith
  have h₂ := mul_nonneg h₁ (sq_nonneg T)
  constructor <;> nlinarith

theorem level_cube {N r : ℕ} {T : ℝ} (hN : 0 < N) (hr : 0 < r)
    (hu : log N ≤ T^2) (hl : 3 * T^2 ≤ log r) : N^3 ≤ r := by
  have he : ((N:ℝ)^3) ≤ r := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    push_cast
    linarith
  exact_mod_cast he

private theorem progression_factor {T : ℝ} {N : ℕ} (hT : 256 ≤ T) (hu : log N ≤ T^2) :
    1 + 4 * (1 + 4 * log N) * (1 + log N) ≤ T^5/4 := by
  have hl := log_natCast_nonneg N
  have h₁ : 4 * (1 + 4 * log N) ≤ 20 * T^2 := by nlinarith
  have h₂ : 1 + log N ≤ 2 * T^2 := by nlinarith
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have hf : 1 ≤ T^4 := one_le_pow₀ (by linarith)
  have h₄ := mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ T^4)
  nlinarith

/-- All logarithmic losses in the partial summation step are paid here
before using the window estimate. -/
theorem progression_budget {T C : ℝ} {p r N : ℕ} (hT : 256 ≤ T)
    (hr : T ≤ log r) (hC : C ≤ T) (hN : log N ≤ T^2) :
    (1 + 4 * (1 + 4 * log N) * (1 + log N)) * (C * r / (log r)^(p+6)) ≤
      ((r:ℝ) * (1/T^p) / 2) * log 2 := by
  have hp : 0 < T := by linarith
  have hl := log_natCast_nonneg N
  have hv : C * r / (log r)^(p+6) ≤ T * r / T^(p+6) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
      (by positivity) (pow_le_pow_left₀ hp.le hr _)
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (progression_factor hT hN) (by positivity)).trans ?_
  calc
    _ = ((r:ℝ) * (1/T^p) / 2) * (1/2) := by rw [pow_add]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left half_log_two (by positivity)

namespace ProgressionOffer

variable {p : ℕ} (H : ProgressionOffer (p+6)) {T : ℝ}

theorem threshold_le {r : ℕ} (ht : (H.threshold:ℝ) ≤ T) (hr : T ≤ log r)
    (h : 0 < r) : H.threshold ≤ r := by
  have h' := log_le_sub_one_of_pos (by exact_mod_cast h : (0:ℝ) < r)
  exact_mod_cast (ht.trans (hr.trans (by linarith : log r ≤ (r:ℝ))))

def supply {r N : ℕ} (ht : (H.threshold:ℝ) ≤ T) (hr : 0 < r) (hT : 256 ≤ T)
    (h : T^4 ≤ log ((2*r : ℕ):ℝ)) (hN : 0 < N) (hu : log N ≤ T^2) :
    Distribution r N (H.constant * r / (log r)^(p+6)) :=
  H.estimate r (H.threshold_le ht (base_large hr hT h).1 hr) N
    (level_cube hN hr hu (base_large hr hT h).2)

end ProgressionOffer

end BeyondBox.MarkedThreshold
