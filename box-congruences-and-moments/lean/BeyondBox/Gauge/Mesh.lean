module

public import BeyondBox.Gauge.Bound

/-!
# The content of all bad widths at a fixed size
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

variable {ρ : ℝ≥0∞}

def unitCost (γ δ D : ℝ) (j : ℕ) :=
  C₀ δ / (j*log γ)^2 / (((γ^j)^2)^D)

theorem unit_nn (hg : 1 < γ) (hd : 0 < δ) (D : ℝ) (j : ℕ) :
    0 ≤ unitCost γ δ D j := by
  have := zero_lt_one.trans hg
  unfold unitCost C₀
  positivity

theorem mesh_events (hg : 1 < γ) (hD : 0 ≤ D) (hD' : D ≤ 1) (hd : 0 < δ)
    (hd' : δ ≤ 1) (hX : 0 < X) (hj : 0 < j) (hm : j ≤ m) (hn : 2 ≤ size γ m)
    (hρ : ENNReal.ofReal ((size γ m:ℝ)⁻¹) ≤ ρ) (neg : Bool) :
    content D ρ (events γ δ neg X m) ≤ ENNReal.ofReal
      (unitCost γ δ D j * (geometric γ * X^(2-D))) := by
  have h₀ := zero_lt_one.trans hg
  have hu := unit_nn hg hd D j
  unfold events
  refine (measure_biUnion_finset_le ..).trans ?_
  trans ∑ i ∈ mesh γ X, ENNReal.ofReal (unitCost γ δ D j * (γ^i)^(2-D))
  · refine sum_le_sum fun i hi => ?_
    have hp := width_pos hg i
    refine (one_event hD hd hd' hp (width_le hg hi) hn hρ neg).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hq := (pow_le_pow_right₀ hg.le hm).trans (grid_size hg m).1
    have hl := log_le_log (by positivity) hq
    rw [log_pow] at hl
    have ht := log_pos hg
    have hc : 0 ≤ C₀ δ := by unfold C₀; positivity
    rw [width,inv_inv,unitCost]
    gcongr
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),← mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mesh_power hg hX hD') hu)

end Spectrum

end BeyondBox.Pairs
