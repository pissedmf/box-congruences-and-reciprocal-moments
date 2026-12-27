module

public import BeyondBox.ProductDensity.Products
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The powered-uniform multiplier law and its contraction rate
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Interval

/-- Uniform multipliers before taking the power. -/
def unitLaw : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

instance : IsProbabilityMeasure unitLaw := by
  refine ⟨?_⟩
  rw [unitLaw, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

def powered (θ z : ℝ) := z ^ θ⁻¹

@[fun_prop] theorem measurable_powered (θ : ℝ) : Measurable (powered θ) := by
  unfold powered
  fun_prop

/-- Arratia multiplier distribution. -/
def arratia (θ : ℝ) := unitLaw.map (powered θ)

instance (θ : ℝ) : IsProbabilityMeasure (arratia θ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_powered θ).aemeasurable).mpr inferInstance

theorem arratia_positive (θ : ℝ) : ∀ᵐ u ∂arratia θ, 0 < u := by
  rw [arratia, ae_map_iff (p := fun y ↦ 0 < y) (measurable_powered _).aemeasurable
    (measurableSet_lt measurable_const measurable_id)]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
    with z hz
  exact Real.rpow_pos_of_pos hz.1 _

theorem arratia_ac {θ : ℝ} (hθ : 0 < θ) : arratia θ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_
  rw [arratia, Measure.map_apply (measurable_powered _) hs, unitLaw,
    Measure.restrict_apply (hs.preimage (measurable_powered _))]
  let f : ℝ → ℝ := fun x ↦ x ^ θ
  have hd : DifferentiableOn ℝ f (s ∩ Ioi 0) := fun _ hx ↦
    (Real.differentiableAt_rpow_const_of_ne θ (ne_of_gt hx.2)).differentiableWithinAt
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd (measure_mono_null inter_subset_left hzero))
  intro x hx
  exact ⟨powered θ x, ⟨hx.1, Real.rpow_pos_of_pos hx.2.1 _⟩, Real.rpow_inv_rpow hx.2.1.le hθ.ne'⟩

theorem unit_integrable_log : Integrable Real.log unitLaw := by
  unfold unitLaw
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1

theorem unit_mean_log : (∫ z, Real.log z ∂unitLaw) = -1 := by
  rw [unitLaw, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_log_from_zero]
  simp

private theorem log_powered (θ : ℝ) :
    (Real.log ∘ powered θ) =ᵐ[unitLaw] (fun z ↦ θ⁻¹ * Real.log z) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))]
    with z hz
  exact Real.log_rpow hz.1 _

theorem arratia_integrable_log (θ : ℝ) : Integrable Real.log (arratia θ) := by
  rw [arratia, integrable_map_measure Real.measurable_log.aestronglyMeasurable
    (measurable_powered _).aemeasurable]
  exact (unit_integrable_log.const_mul _).congr (log_powered θ).symm

theorem arratia_mean_log (θ : ℝ) :
    (∫ y, Real.log y ∂arratia θ) = -θ⁻¹ := by
  rw [arratia, integral_map (measurable_powered _).aemeasurable
    Real.measurable_log.aestronglyMeasurable, integral_congr_ae
      (show (fun z ↦ Real.log (powered θ z)) =ᵐ[unitLaw] (fun z ↦ θ⁻¹ * Real.log z) from log_powered θ),
    integral_const_mul, unit_mean_log]
  ring

theorem arratia_multiplier {θ : ℝ} (hθ : 0 < θ) : Multiplier (arratia θ) :=
  ⟨arratia_positive _, arratia_ac hθ, arratia_integrable_log _, by
    rw [arratia_mean_log]; exact neg_neg_of_pos (by positivity)⟩

@[simp] theorem rate_arratia (θ : ℝ) : rate (arratia θ) = θ⁻¹ := by
  rw [rate, arratia_mean_log, neg_neg]

theorem binary_gap {θ : ℝ} (hθ : 0 < θ) :
    rate (arratia θ) < Real.log 2 ↔ 1 / Real.log 2 < θ := by
  rw [rate_arratia, one_div, inv_lt_iff_one_lt_mul₀ hθ,
    inv_lt_iff_one_lt_mul₀ (Real.log_pos (by norm_num)), mul_comm]

end BeyondBox.ProductDensity
