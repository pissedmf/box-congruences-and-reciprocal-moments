module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# An exact projective-slope formula for the archimedean volume
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

def delta (u v : ℝ) := (u ^ 2 - v ^ 2) ^ 4 * (4 * u ^ 2 - 31 * v ^ 2) ^ 3
def region : Set (ℝ × ℝ) := {z | |delta z.1 z.2| ∈ Ioc (0 : ℝ) 1}
def radius (t : ℝ) := |delta t 1| ^ (-(1 / 14 : ℝ))
def integrand (t : ℝ) := |delta t 1| ^ (-(1 / 7 : ℝ))

theorem region_measurable : MeasurableSet region := by
  have hm : Measurable (fun z : ℝ × ℝ => |delta z.1 z.2|) := by unfold delta; fun_prop
  exact hm measurableSet_Ioc

theorem projective_height (t v : ℝ) : |delta (t * v) v| = |v| ^ 14 * |delta t 1| := by
  rw [show delta (t * v) v = v ^ 14 * delta t 1 by unfold delta; ring, abs_mul, abs_pow]

theorem radius_sq (t : ℝ) : radius t ^ 2 = integrand t := by
  rw [radius, integrand, ← Real.rpow_mul_natCast (abs_nonneg _)]
  congr 1
  norm_num

theorem radial_section {v : ℝ} (hv : v ≠ 0) (t : ℝ) :
    (t * v, v) ∈ region ↔ v ∈ Icc (-radius t) (radius t) := by
  change |delta (t * v) v| ∈ Ioc (0 : ℝ) 1 ↔ _
  rw [projective_height, mem_Ioc, mem_Icc, ← abs_le]
  have h := abs_pos.mpr hv
  by_cases hz : delta t 1 = 0
  · rw [radius, hz, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
    simp [hv]
  have hd := abs_pos.mpr hz
  have hr : radius t ^ 14 = |delta t 1|⁻¹ := by
    rw [radius, ← Real.rpow_mul_natCast hd.le]
    norm_num
    exact Real.rpow_neg_one _
  rw [and_iff_right (mul_pos (pow_pos h 14) hd),
    ← pow_le_pow_iff_left₀ h.le (show 0 ≤ radius t by unfold radius; positivity)
      (by decide : (14 : ℕ) ≠ 0), hr, ← one_div, le_div_iff₀ hd]

theorem absolute_interval {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ v : ℝ in Icc (-r) r, ENNReal.ofReal |v|) = ENNReal.ofReal (r ^ 2) := by
  have hc : Continuous (fun v : ℝ => |v|) := continuous_id.abs
  have h₁ : (∫ v in -r..(0 : ℝ), |v|) = ∫ v in -r..(0 : ℝ), -v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (neg_nonpos.mpr hr)] at hv
    exact abs_of_nonpos hv.2
  have h₂ : (∫ v in (0 : ℝ)..r, |v|) = ∫ v in (0 : ℝ)..r, v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le hr] at hv
    exact abs_of_nonneg hv.1
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
    (Filter.Eventually.of_forall fun v => abs_nonneg v), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-r) 0)
      (hc.intervalIntegrable 0 r), h₁, h₂, intervalIntegral.integral_neg,
      integral_id, integral_id]
  congr 1
  ring

/-- This version of the change of variables uses Tonelli, even before establishing
finiteness of either side. Both signs of the second coordinate are included. -/
theorem area_formula :
    volume region = ∫⁻ t : ℝ, ENNReal.ofReal (integrand t) := by
  let E : Set (ℝ × ℝ) := (fun z : ℝ × ℝ => (z.1 * z.2, z.2)) ⁻¹' region
  have hE : MeasurableSet E :=
    (show Measurable (fun z : ℝ × ℝ => (z.1 * z.2, z.2)) by fun_prop) region_measurable
  let g := E.indicator (fun z : ℝ × ℝ => ENNReal.ofReal |z.2|)
  have hg : Measurable g := Measurable.indicator (by fun_prop) hE
  calc
    volume region = ∫⁻ v : ℝ, ∫⁻ t : ℝ, g (t, v) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm region_measurable]
      apply lintegral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℝ)] with v hv
      let s := (fun u : ℝ => (u, v)) ⁻¹' region
      have hs : MeasurableSet ((· * v) ⁻¹' s) := by
        exact (show Measurable (fun t : ℝ => (t * v, v)) by fun_prop) region_measurable
      change volume s = _
      rw [show (fun t => g (t, v)) = ((· * v) ⁻¹' s).indicator
        (fun _ => ENNReal.ofReal |v|) by rfl, lintegral_indicator hs, setLIntegral_const,
        Real.volume_preimage_mul_right hv, ← mul_assoc,
        ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hv,
        abs_one, ENNReal.ofReal_one, one_mul]
    _ = ∫⁻ z : ℝ × ℝ, g z := (lintegral_prod_symm' g hg).symm
    _ = ∫⁻ t : ℝ, ∫⁻ v : ℝ, g (t, v) := lintegral_prod g hg.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro t
      rw [← radius_sq]
      have he : (fun v => g (t, v)) =
          (Icc (-radius t) (radius t)).indicator (fun v => ENNReal.ofReal |v|) := by
        funext v
        by_cases hv : v = 0
        · subst v
          simp [g, Set.indicator]
        simp only [g, E, indicator, mem_preimage, radial_section hv]
      rw [he, lintegral_indicator measurableSet_Icc]
      exact absolute_interval (by unfold radius; positivity)

end BeyondBox.SymmetricCover
