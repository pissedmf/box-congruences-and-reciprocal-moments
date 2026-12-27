module

public import BeyondBox.Obstruction.Type

/-!
# A single mass transference input for two powers of the logarithm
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

def cost (D : ℝ) (k : ℕ) (r : ℝ) := r^D / (-log r)^k

def logMass (D : ℝ) (k : ℕ) : Measure ℝ :=
  Measure.mkMetric fun r => ENNReal.ofReal (cost D k r.toReal)

def frequentSet (r : ℕ → ℝ) := {x ∈ Set.Ioo (0:ℝ) 1 | Irrational x ∧ recurs x r}

/-- Rational-grid consequence of Beresnevich and Velani, Mass Transference Principle,
Theorem 2, in one dimension. The gauges only specify their germs at zero.
A constant multiple of the enlarged radii suffices by Dirichlet approximation. -/
def RationalTransfer := ∀ D : ℝ, 0 < D → D < 1 → ∀ (k : ℕ) (r : ℕ → ℝ),
  Tendsto r atTop (𝓝 0) → (∀ᶠ n in atTop, 0 < r n) → ∀ c : ℝ, 0 < c →
    (∀ᶠ n : ℕ in atTop, c/(n:ℝ)^2 ≤ cost D k (r n)) →
      logMass D k (frequentSet r) ≠ 0

theorem logMass_six (D : ℝ) : logMass D 6 = critical D := rfl

theorem logMass_le (hd : 0 < D) (k : ℕ) : logMass D k ≤ (μH[D] : Measure ℝ) := by
  have ht := ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)
  rw [ENNReal.toReal_zero] at ht
  have hs := exp_pos (-1)
  apply Measure.mkMetric_mono
  filter_upwards [ht.eventually (gt_mem_nhds hs),
    gt_mem_nhds (by simp : (0:ℝ≥0∞) < ⊤)] with r hr hr'
  by_cases he : r = 0
  · simp [he,cost,Real.zero_rpow hd.ne']
  have hp := ENNReal.toReal_pos he hr'.ne
  have hl : 1 ≤ -log r.toReal := by
    have hh := log_lt_log hp hr
    rw [log_exp] at hh
    linarith
  have hv : cost D k r.toReal ≤ r.toReal^D :=
    div_le_self (by positivity) (one_le_pow₀ hl)
  have h := ENNReal.ofReal_le_ofReal hv
  rw [← ENNReal.ofReal_rpow_of_nonneg hp.le hd.le,ENNReal.ofReal_toReal hr'.ne] at h
  exact h

theorem logMass_lower {S : Set ℝ} (hd : 0 < D) (h : logMass D k S ≠ 0) :
    ENNReal.ofReal D ≤ dimH S := by
  have hv : μH[D] S ≠ 0 := fun hv => h ((Measure.absolutelyContinuous_of_le (logMass_le hd k)) hv)
  rw [ENNReal.ofReal_eq_coe_nnreal hd.le]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  exact hv

def precision (t : ℝ) (k n : ℕ) :=
  (n:ℝ)^(-nu t) * ((log n)^((k:ℝ)/dim t) * radius t)

theorem precision_zero (t : ℝ) : precision t 0 = fun n : ℕ => radius t * (n:ℝ)^(-nu t) := by
  ext n
  simp [precision,mul_comm]

theorem precision_lo (ht : 0 < t) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-(nu t+1)) ≤ precision t k n := by
  have ht' := dim_pos ht
  have he := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  filter_upwards [he,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (radius t)⁻¹),eventually_gt_atTop 0] with n hn hr hN
  have hp : 0 < (n:ℝ) := by positivity
  have hh : (n:ℝ)⁻¹ ≤ radius t := inv_le_comm₀ hp (radius_pos _) |>.mpr hr
  have hv : (1:ℝ) ≤ (log n)^((k:ℝ)/dim t) := Real.one_le_rpow hn (by positivity)
  rw [neg_add,rpow_add hp,rpow_neg_one,precision]
  exact mul_le_mul_of_nonneg_left (hh.trans (le_mul_of_one_le_left (radius_pos _).le hv))
    (by positivity)

end Spectrum

end BeyondBox.Pairs
