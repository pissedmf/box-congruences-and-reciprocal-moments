module

public import BeyondBox.MetricLaw.Risk

/-!
# Reciprocal width summation at the logarithmic cutoff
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

def threshold (γ s : ℝ) (j : ℕ) := (γ^j)^2 / (j:ℝ)^(2+2*s)

def series (γ δ s : ℝ) (j : ℕ) :=
  coeff δ * (geometric γ * (1/(j:ℝ)^(1+s)) + 3*(1/(j:ℝ)^3))

theorem series_summable (hs : 0 < s) (γ δ : ℝ) : Summable (series γ δ s) :=
  (((summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+s)).mul_left (geometric γ)).add
    ((summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left 3)).mul_left (coeff δ)

theorem risk_sum (hg : 1 < γ) (hd : 0 < δ) (hs : 0 < s) (hj : 0 < j) :
    ∑ i ∈ mesh γ (threshold γ s j),
        coeff δ * ((j:ℝ)^(1+s)/(γ^j)^2 * γ^i + 1/(j:ℝ)^4) ≤ series γ δ s j := by
  have hp := zero_lt_one.trans hg
  have ht : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hm : threshold γ s j ≤ (γ^j)^2 := by
    exact div_le_self (sq_nonneg _) (Real.one_le_rpow ht (by positivity))
  have ha := mesh_card hg hj hm
  have hb := mesh_sum hg (by unfold threshold; positivity : 0 ≤ threshold γ s j)
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,series]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (coeff_pos hd).le
  · refine le_trans (mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ (j:ℝ)^(1+s)/(γ^j)^2)) ?_
    have he : (j:ℝ)^(2+2*s) = ((j:ℝ)^(1+s))^2 := by
      rw [← rpow_mul_natCast (by positivity)]
      norm_num
      ring_nf
    rw [threshold,he]
    exact le_of_eq (by field_simp)
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1/(j:ℝ)^4)).trans ?_
  exact le_of_eq (by field_simp)

theorem log_test (hg : 1 < γ) (h₂ : γ ≤ 2) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : 0 < s) (neg : Bool) :
    Test volume.toOuterMeasure γ δ neg (threshold γ s) := by
  refine ⟨_,series_summable hs γ δ,?_⟩
  filter_upwards [cap_fourth hs,eventually_gt_atTop 0,size_large hg
    (by simp : (0:ℝ≥0∞)<⊤)] with j he hj hn
  have hp := zero_lt_one.trans hg
  have hc := coeff_pos hd
  have hv := geometric_pos hg
  refine ⟨by unfold series; positivity,fun m hl hu => ?_⟩
  unfold events
  refine (measure_biUnion_finset_le ..).trans ?_
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (risk_sum hg hd hs hj))
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine sum_le_sum fun i hi => ?_
  have hh := ENNReal.ofReal_le_ofReal (risk hg h₂ hd hd' hj hl hu (hn m hl).1 he hi neg)
  rw [failure,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top_of_subset
    Set.inter_subset_right (by finiteness))] at hh
  exact hh

end Spectrum

end BeyondBox.Pairs
