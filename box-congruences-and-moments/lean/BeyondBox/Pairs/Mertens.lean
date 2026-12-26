module

public import BeyondBox.Pairs.Primitive

/-!
# Obtaining an oscillatory bound from a quantitative reciprocal-prime estimate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open MeasureTheory

namespace PrimeSum

variable {U V z D : ℝ} {s : Finset ℕ}

/-- On every terminal subinterval the Mertens error is at most D/t².
The interval is closed on the left and open on the right. -/
structure Accurate (s : Finset ℕ) (U V D : ℝ) : Prop where
  low : 1 ≤ U
  order : U ≤ V
  nonneg : 0 ≤ D
  loc : ∀ p ∈ s, log p ∈ Set.Ico U V
  estimate : ∀ t ∈ Set.Icc U V, |tail s t - (log V - log t)| ≤ D/t^2

namespace Accurate

variable (h : Accurate s U V D)
include h

theorem start : |mass s - (log V - log U)| ≤ D := by
  have ht : tail s U = mass s := by
    unfold tail
    rw [filter_true_of_mem (fun p hp => (h.loc p hp).1)]
  rw [← ht]
  exact (h.estimate U ⟨le_rfl,h.order⟩).trans
    (div_le_self h.nonneg (one_le_pow₀ h.low))

theorem compare {t : ℝ} (ht : t ∈ Set.Icc U V) (z : ℝ) :
    |tail s t * slope z t - deriv V z t| ≤ (D * |z| + 1/|z|)/t^2 := by
  have he : |slope z t| ≤ |z| := by
    rw [slope,abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  rw [deriv,← sub_add,← sub_mul,add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul (h.estimate t ht) he (abs_nonneg _) (by have := h.nonneg; positivity)).trans_eq
      (by ring)
  · rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg t),← div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)

theorem uniform (hl : 1 ≤ |z| * U) (hu : |z| ≤ 16 * U) :
    |oscillate s z| ≤ 17*D + 3 := by
  have hp := h.low
  have hq := h.order
  have hd := h.nonneg
  have hU : 0 < U := zero_lt_one.trans_le hp
  have hz : z ≠ 0 := by intro he; norm_num [he] at hl
  have hr (t : ℝ) (ht : U ≤ t) : |rem z t| ≤ 1 := by
    rw [rem,abs_div,abs_mul,abs_of_pos (hU.trans_le ht)]
    exact div_le_one_of_le₀ ((abs_sin_le_one _).trans
      (hl.trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))) (by have := hU.trans_le ht; positivity)
  obtain ⟨hi,he⟩ := summation (fun p hp => Set.Ico_subset_Icc_self (h.loc p hp)) z
  have hb := base hU hq hz hi (by positivity) (fun _ ht => h.compare ht z)
  have ha : (D * |z| + 1/|z|)/U ≤ 16*D+1 := by
    rw [div_le_iff₀ hU]
    have hu' : 1 / |z| ≤ U := (div_le_iff₀ (abs_pos.mpr hz)).mpr (by rwa [mul_comm])
    nlinarith [mul_le_mul_of_nonneg_left hu hd]
  have hc : |(mass s - (log V - log U)) * cos (z*U)| ≤ D := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans h.start
  have h₁ := abs_le.mp (hr U le_rfl)
  have h₂ := abs_le.mp (hr V hq)
  replace hb := abs_le.mp (hb.trans ha)
  replace hc := abs_le.mp hc
  unfold main at hb
  rw [he,abs_le]
  constructor <;> linarith

end Accurate

end PrimeSum

end BeyondBox.Pairs
