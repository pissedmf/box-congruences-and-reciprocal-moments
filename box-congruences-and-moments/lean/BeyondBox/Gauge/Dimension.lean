module

public import BeyondBox.Gauge.Null

/-!
# From the critical gauge to ordinary Hausdorff dimension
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

theorem near_zero (hs : D < s) : ∀ᶠ r : ℝ in 𝓝[>] 0, r^s ≤ fee D r := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero 6 (sub_neg.mpr hs)).eventuallyLE
  filter_upwards [h,eventually_mem_nhdsWithin, (gt_mem_nhds zero_lt_one :
    Set.Iio (1:ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds] with r hr hp hu
  change 0 < r at hp
  change r < 1 at hu
  have hl := neg_pos.mpr (log_neg hp hu)
  have he : |log r|^(6:ℝ) = (-log r)^6 := by
    rw [abs_of_neg (log_neg hp hu),show (6:ℝ)=↑(6:ℕ) by norm_num,rpow_natCast]
  rw [he,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    rpow_sub hp] at hr
  rw [fee,le_div_iff₀ (by positivity),mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hr

theorem comparison (hd : 0 < D) (hs : D < s) : (μH[s] : Measure ℝ) ≤ critical D := by
  obtain ⟨a,ha,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (near_zero hs)
  change 0 < a at ha
  have ht := ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)
  rw [ENNReal.toReal_zero] at ht
  apply Measure.mkMetric_mono
  filter_upwards [ht.eventually (gt_mem_nhds ha),gt_mem_nhds
    (by simp : (0:ℝ≥0∞) < ⊤)] with r hr hr'
  by_cases he : r = 0
  · simp [he,ENNReal.zero_rpow_of_pos (hd.trans hs)]
  have hp := ENNReal.toReal_pos he hr'.ne
  have hl : r.toReal^s ≤ fee D r.toReal := h ⟨hp,hr⟩
  have hh := ENNReal.ofReal_le_ofReal hl
  rw [← ENNReal.ofReal_rpow_of_nonneg hp.le (hd.trans hs).le,ENNReal.ofReal_toReal hr'.ne] at hh
  exact hh

def exceptional (t : ℝ) := {x ∈ Set.Ico (0:ℝ) 1 | ¬Uniform x t}

theorem null (ht : 0 < t) (ht' : t < 2) :
    critical (dim t) (exceptional t) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (power ht ht'))
  exact fun _ he hx => he.2 (hx he.1)

theorem upper_dimension (ht : 0 < t) (ht' : t < 2) :
    dimH (exceptional t) ≤ ENNReal.ofReal (dim t) := by
  refine Correlation.Cantor.dim_upper fun s hs => ?_
  exact (Measure.absolutelyContinuous_of_le
    (comparison (dim_pos ht) hs)) (null ht ht')

end Spectrum

end BeyondBox.Pairs
