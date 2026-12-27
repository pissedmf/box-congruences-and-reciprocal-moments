module

public import BeyondBox.DigitPath.Ticket
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Mass distribution for images of address sets
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open MeasureTheory
open scoped Topology ENNReal

namespace Law

variable {A : Law} {s K : ℝ}

def addresses (A : Law) (S : Set ℝ) := {x ∈ root.room | A.imageValue x ∈ S}

theorem addresses_finite (A : Law) (S : Set ℝ) : volume (A.addresses S) ≠ ⊤ :=
  ne_top_of_le_ne_top root.finite (measure_mono (fun _ hx => hx.1))

theorem Density.distribution (d : A.Density s K) (hs : 0 < s) (hs' : s ≤ 1) (hK : 1 ≤ K)
    (S : Set ℝ) (hS : Metric.ediam S ≠ ⊤) :
    volume (A.addresses S) ≤ (⨆ _ : S.Nonempty, Metric.ediam S ^ s) * ENNReal.ofReal (4*K) := by
  rcases S.eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp [he,addresses]
  let r := (Metric.ediam S).toReal
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hx : volume.real (A.addresses S) ≤ 4*K*r^s := by
    have hg : Tendsto (fun t : ℝ => 4*K*t^s) (𝓝[>] r) (𝓝 (4*K*r^s)) :=
      ((Real.continuous_rpow_const hs.le).continuousAt.continuousWithinAt.tendsto).const_mul _
    apply ge_of_tendsto hg
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    change r < t at ht
    refine d.frost hs hs' hK (hr.trans_lt ht) (z:=z) (fun _ hv => hv.1) ?_
    intro y hy
    have hv := Metric.edist_le_ediam_of_mem hy.2 hz
    rw [edist_dist,Real.dist_eq] at hv
    exact ((ENNReal.ofReal_le_iff_le_toReal hS).mp hv).trans ht.le
  have ht := ENNReal.ofReal_le_ofReal hx
  rw [Measure.real_def,ENNReal.ofReal_toReal (A.addresses_finite S),
    ENNReal.ofReal_mul (by linarith : 0 ≤ 4*K),← ENNReal.ofReal_rpow_of_nonneg hr hs.le,
    show ENNReal.ofReal r = _ from ENNReal.ofReal_toReal hS,mul_comm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (le_iSup (fun _ : S.Nonempty => Metric.ediam S ^ s) ⟨z,hz⟩) bot_le)

theorem Density.dimension (d : A.Density s K) (hs : 0 < s) (hs' : s ≤ 1)
    (hK : 1 ≤ K) {S : Set ℝ} (h : volume (A.addresses S) ≠ 0) :
    ENNReal.ofReal s ≤ dimH S := by
  let C := ENNReal.ofReal (4*K)
  have hc : 0 < C := ENNReal.ofReal_pos.mpr (by linarith)
  have hf : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb : volume (A.addresses S)/C ≤ μH[s] S := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (1:ℝ≥0∞) zero_lt_one (le_iInf₂ (fun t ht => le_iInf fun hd => ?_))
    have he : A.addresses S ⊆ ⋃ n, A.addresses (t n) := by
      rintro x ⟨hx,hsx⟩
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (ht hsx)
      exact Set.mem_iUnion.mpr ⟨n,hx,hn⟩
    rw [ENNReal.div_le_iff hc.ne' hf,← ENNReal.tsum_mul_right]
    exact (measure_mono he).trans ((measure_iUnion_le _).trans
      (tsum_le_tsum fun i => d.distribution hs hs' hK (t i)
        ((hd i).trans_lt ENNReal.one_lt_top).ne))
  have hh : μH[s] S ≠ 0 := (lt_of_lt_of_le (ENNReal.div_pos h hf) hb).ne'
  rw [ENNReal.ofReal_eq_coe_nnreal hs.le]
  exact le_dimH_of_hausdorffMeasure_ne_zero hh

end Law

end BeyondBox.DigitPath
