module

public import BeyondBox.Gauge.Radius

/-!
# The logarithmic cost of a single exceptional event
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

theorem one_event (hD : 0 ≤ D) (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 0 < p)
    (hp' : p ≤ 1/2) (hN : 2 ≤ N) (hρ : ENNReal.ofReal ((N:ℝ)⁻¹) ≤ ρ) (neg : Bool) :
    content D ρ (failure neg δ N p) ≤ ENNReal.ofReal
      (C₀ δ / (log N)^2 / (((N:ℝ)^2)^D) * (p⁻¹)^(2-D)) := by
  let u := left neg p
  let r := δ*p/8/(N:ℝ)^2
  have he : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0:ℝ) < N := by linarith
  have ht := log_pos (by linarith : (1:ℝ) < N)
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ p/(N:ℝ)^2 :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hx : r ≤ (N:ℝ)⁻¹ :=
    hu.trans (by rw [← one_div,div_le_div_iff₀ (by positivity) hn]; nlinarith)
  have hs : r < 1 := hx.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have ha := cover (B:=halo N u p δ) hD hr hs ((ENNReal.ofReal_le_ofReal hx).trans hρ)
    (show failure neg δ N p ⊆ Set.Ico 0 1 from Set.inter_subset_right)
    (fun _ h _ hl => halo_mem hd hp h.1 hl)
  refine ha.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← fee_calc hd hp hN D]
  apply mul_le_mul _ (fee_bound hD hN hp (by linarith) hr hu) (fee_nonneg D hr.le)
    (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (halo_bound hd hd' hp hp' (by omega) u).trans ?_
  gcongr
  · exact H_nn _
  exact (harmonic_log hN).1

theorem size_large (hg : 1 < γ) (hρ : 0 < ρ) :
    ∀ᶠ j in atTop, ∀ m : ℕ, j ≤ m →
      2 ≤ size γ m ∧ ENNReal.ofReal ((size γ m:ℝ)⁻¹) ≤ ρ := by
  have hv := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (sized hg)
  have ha := ENNReal.tendsto_ofReal hv.inv_tendsto_atTop
  rw [ENNReal.ofReal_zero] at ha
  obtain ⟨k,hk⟩ := eventually_atTop.mp (((sized hg).eventually (eventually_ge_atTop 2)).and
    (ha.eventually (ge_mem_nhds hρ)))
  filter_upwards [eventually_ge_atTop k] with j hj m hm
  exact hk m (hj.trans hm)

end Spectrum

end BeyondBox.Pairs
