module

public import BeyondBox.Ordinary.Approximate

/-!
# The pair correlation limit for every continuous compactly supported distance test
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

variable {f : ℝ → ℝ}

theorem distance_tests (hc : Centered x 1) (hl : Light x) (hf : Continuous f)
    (hL : 0 < L) (hz : ∀ y, L < y → f y = 0) : rule x L f := by
  have hi : IntegrableOn f (Set.Icc 0 L) := hf.integrableOn_Icc
  refine ⟨hi,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  let δ := ε / (4*(L+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hh : δ*(4*(L+1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨g,hg,ha,hb⟩ := partition hc hl hL hf hd
  have hv := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=fun y => f y - g y)
    (s:=Set.Icc 0 L) (by finiteness) (C:=δ) (fun y hy => by simpa using ha y hy)
  rw [volume_real_Icc,sub_zero,max_eq_left hL.le,integral_sub hi hg.1,norm_eq_abs] at hv
  filter_upwards [Metric.tendsto_nhds.mp hg.2 _ (half_pos he),
    (distance_law hc hl hL.le).eventually (gt_mem_nhds (by linarith : L < L+1))]
    with N hn hm
  have hu := (obs_error ha (fun y hy => (hz y hy).trans (hb y hy).symm) x N).trans
    (mul_le_mul_of_nonneg_left hm.le hd.le)
  rw [Real.dist_eq,abs_lt] at hn ⊢
  rw [abs_le] at hu hv
  constructor <;> linarith

/-- A symmetric translation-invariant test of two points is determined by
its restriction to (0,t) with t nonnegative. -/
def Ordinary (x : ℝ) := ∀ f : ℝ → ℝ, Continuous f →
  (∃ B, ∀ y, B < y → f y = 0) →
  Tendsto (observations x f) atTop (𝓝 (∫ y in Set.Ici 0, f y))

theorem ordinary (hc : Centered x 1) (hl : Light x) : Ordinary x := by
  rintro f hf ⟨B,hB⟩
  let L := max B 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right ..)
  have hz (y : ℝ) (hy : L < y) := hB y ((le_max_left B 1).trans_lt hy)
  have he : (∫ y in Set.Ici (0:ℝ), f y) = ∫ y in Set.Icc 0 L, f y := by
    have h : Set.EqOn f ((Set.Iic L).indicator f) (Set.Ici 0) := by
      intro y _
      by_cases hy : y ≤ L
      · exact (Set.indicator_of_mem hy f).symm
      rw [Set.indicator_of_notMem hy,hz y (lt_of_not_ge hy)]
    rw [setIntegral_congr_fun measurableSet_Ici h,setIntegral_indicator measurableSet_Iic]
    rfl
  rw [he]
  exact (distance_tests hc hl hf hL hz).2

end Spectrum

end BeyondBox.Pairs
