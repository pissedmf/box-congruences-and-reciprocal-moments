module

public import BeyondBox.Gauge.Cells

/-!
# The critical logarithmic gauge and its finite-scale content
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

open Metric

def fee (D t : ℝ) := t^D / (-log t)^6

def gauge (D : ℝ) (t : ℝ≥0∞) := ENNReal.ofReal (fee D t.toReal)

def content (D : ℝ) (ρ : ℝ≥0∞) : OuterMeasure ℝ :=
  OuterMeasure.mkMetric'.pre (fun s => gauge D (ediam s)) ρ

def critical (D : ℝ) : Measure ℝ := Measure.mkMetric (gauge D)

theorem critical_null {S : Set ℝ} (h : ∀ ρ : ℝ≥0∞, 0 < ρ → content D ρ S = 0) :
    critical D S = 0 := by
  change (critical D).toOuterMeasure S = 0
  rw [critical,Measure.mkMetric_toOuterMeasure,OuterMeasure.mkMetric,OuterMeasure.mkMetric',
    OuterMeasure.iSup_apply]
  exact le_bot_iff.mp (iSup_le fun ρ => by
    rw [OuterMeasure.iSup_apply]
    exact iSup_le fun hρ => le_of_eq (h ρ hρ))

theorem fee_nonneg (D : ℝ) (hr : 0 ≤ r) : 0 ≤ fee D r := by unfold fee; positivity

theorem fee_le (hd : 0 ≤ D) (hr : 0 < r) (hl : r ≤ s) (hs : s < 1) :
    fee D r ≤ fee D s := by
  have hp := hr.trans_le hl
  have hz := Real.log_neg hp hs
  exact (div_le_div_of_nonneg_right (rpow_le_rpow hr.le hl hd) (show 0 ≤ (-log r)^6 by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos (neg_pos.mpr hz) 6)
      (pow_le_pow_left₀ (by linarith : 0 ≤ -log s) (neg_le_neg (log_le_log hr hl)) 6))

theorem cell_content {ρ : ℝ≥0∞} (hd : 0 ≤ D) (hm : 0 < M) (hl : 1/(M:ℝ) ≤ r)
    (hr : r < 1) (hρ : ENNReal.ofReal r ≤ ρ) (i : ℕ) :
    content D ρ (cell M i) ≤ ENNReal.ofReal (fee D r) := by
  have ht : ediam (cell M i) ≤ ρ := (cell_diam M i).le.trans
    ((ENNReal.ofReal_le_ofReal hl).trans hρ)
  unfold content
  refine (OuterMeasure.mkMetric'.pre_le ht).trans ?_
  simp only [cell_diam,gauge,ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(M:ℝ))]
  exact ENNReal.ofReal_le_ofReal (fee_le hd (by positivity) hl hr)

theorem cover {ρ : ℝ≥0∞} {S B : Set ℝ} (hd : 0 ≤ D) (hp : 0 < r) (hr : r < 1)
    (hρ : ENNReal.ofReal r ≤ ρ) (hs : S ⊆ Set.Ico 0 1)
    (hb : ∀ x ∈ S, ∀ y, |x-y| ≤ r → y ∈ B) :
    content D ρ S ≤ ENNReal.ofReal ((2/r * law.real B) * fee D r) := by
  let M := ⌈1/r⌉₊
  have hm : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hl : 1/(M:ℝ) ≤ r :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_le_iff₀ hp).mp (Nat.le_ceil _))
  have hu : (M:ℝ) ≤ 2/r := by
    apply le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/r)).le
    field_simp
    linarith
  refine (measure_mono (cells hm hs)).trans ((measure_biUnion_finset_le ..).trans ?_)
  refine (sum_le_sum fun i _ => cell_content hd hm hl hr hρ i).trans ?_
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_right ?_ (fee_nonneg D hp.le)
  have hh := busy_count hm hl hb
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hu measureReal_nonneg)

end Spectrum

end BeyondBox.Pairs
