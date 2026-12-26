module

public import BeyondBox.Dimension.Frost
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The mass distribution principle directly from arbitrary countable covers
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

open MeasureTheory
variable {E : Set ℝ} {s c σ ρ : ℝ}

namespace Family

variable (F : Family)

def addresses (S : Set ℝ) := {x ∈ unit | F.value x ∈ S}

theorem distribution (hs : 0 < s) (hl : s < exponent F.d) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K ≠ ⊤ ∧ ∀ S : Set ℝ, Metric.ediam S ≠ ⊤ →
      volume (F.addresses S) ≤ (⨆ _ : S.Nonempty, Metric.ediam S ^ s) * K := by
  obtain ⟨K,hK,h⟩ := F.frost hs hl
  have hk : 0 < K := by linarith
  refine ⟨ENNReal.ofReal K,ENNReal.ofReal_pos.mpr hk,ENNReal.ofReal_ne_top,?_⟩
  intro S hS
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · simp [he,addresses]
  let r := (Metric.ediam S).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hu : volume.real (F.addresses S) ≤ K*r^s := by
    have hg : Tendsto (fun t : ℝ => K*t^s) (𝓝[>] r) (𝓝 (K*r^s)) :=
      ((Real.continuous_rpow_const hs.le).continuousAt.continuousWithinAt.tendsto).const_mul K
    apply ge_of_tendsto hg
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change r < t at ht
    refine h t x _ (fun _ hv => hv.1) (hr.trans_lt ht) ?_
    intro y hy
    have hv := Metric.edist_le_ediam_of_mem hy.2 hx
    rw [edist_dist,Real.dist_eq] at hv
    exact ((ENNReal.ofReal_le_iff_le_toReal hS).mp hv).trans ht.le
  have ht := ENNReal.ofReal_le_ofReal hu
  rw [Measure.real_def,ENNReal.ofReal_toReal (finite (E:=F.addresses S) (fun _ he => he.1)),
    ENNReal.ofReal_mul hk.le,← ENNReal.ofReal_rpow_of_nonneg hr hs.le,
    show ENNReal.ofReal r = _ from ENNReal.ofReal_toReal hS,mul_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_iSup (fun _ : S.Nonempty => Metric.ediam S ^ s) ⟨x,hx⟩) bot_le)

theorem mass_dimension {S : Set ℝ} (hs : 0 < s) (hl : s < exponent F.d)
    (h : volume (F.addresses S) ≠ 0) : ENNReal.ofReal s ≤ dimH S := by
  obtain ⟨K,hk,hK,h'⟩ := F.distribution hs hl
  have hb : volume (F.addresses S)/K ≤ μH[s] S := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (1:ℝ≥0∞) zero_lt_one (le_iInf₂ (fun t ht => le_iInf fun hd => ?_))
    have he : F.addresses S ⊆ ⋃ n, F.addresses (t n) := by
      rintro x ⟨hx,hs'⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (ht hs')
      exact Set.mem_iUnion.mpr ⟨n,hx,hn⟩
    rw [ENNReal.div_le_iff hk.ne' hK,← ENNReal.tsum_mul_right]
    exact (measure_mono he).trans ((measure_iUnion_le _).trans
      (tsum_le_tsum fun i => h' (t i) ((hd i).trans_lt ENNReal.one_lt_top).ne))
  have hh : μH[s] S ≠ 0 := (lt_of_lt_of_le (ENNReal.div_pos h hK) hb).ne'
  rw [ENNReal.ofReal_eq_coe_nnreal hs.le]
  exact le_dimH_of_hausdorffMeasure_ne_zero hh

end Family

end Cantor

end Correlation

end BeyondBox.Pairs
