module

public import BeyondBox.ProductDensity.Paths
public import BeyondBox.ProductDensity.JointLp
public import BeyondBox.RandomOscillation.Expansion
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Convolution bands, moment expansion and direction dependence
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Classical

namespace BeyondBox.ProductDensity

open RandomOscillation

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Ω → Measure ℝ}

/-- All probabilistic arguments take as input the jointly measurable transform. -/
def MeasurableHat (ρ : Ω → Measure ℝ) : Prop :=
  Measurable (Function.uncurry fun ω ↦ hat (ρ ω))

theorem MeasurableHat.band (h : MeasurableHat ρ) (n : ℕ) (x : ℝ) :
    Measurable (fun ω ↦ ProductDensity.band (ρ ω) n x) := by
  have h' : Measurable fun z : Ω × ℝ ↦ wave (x * z.2) * hat (ρ z.1) z.2 :=
    (continuous_wave.measurable.comp (measurable_const.mul measurable_snd)).mul h
  exact (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (freq (2 ^ n)))
    h'.stronglyMeasurable).measurable

variable [∀ ω, IsProbabilityMeasure (ρ ω)]

theorem MeasurableHat.integrable (h : MeasurableHat ρ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (n m : ℕ) (x : ℝ) :
    Integrable (fun ω ↦ ‖ProductDensity.band (ρ ω) n x‖ ^ m) μ := by
  refine Integrable.of_bound (((h.band n x).norm.pow_const m).aestronglyMeasurable)
    ((4 * 2 ^ n : ℝ) ^ m) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_band_le _ _ _) _

theorem MeasurableHat.moment (h : MeasurableHat ρ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : ℕ} (hm : Even m) (n : ℕ) (x : ℝ) :
    (∫ ω, ‖ProductDensity.band (ρ ω) n x‖ ^ m ∂μ) ≤
      ∫ ξ, G μ (fun ω ↦ hat (ρ ω)) ξ ∂prodFreq m (2 ^ n) :=
  moment_le_integral_G (μ := μ) (ν := volume.restrict (freq (2 ^ n)))
    (φ := fun t ↦ wave (x*t)) (f := fun ω ↦ hat (ρ ω)) hm
    (continuous_wave.measurable.comp (measurable_const.mul measurable_id))
    (fun _ ↦ norm_wave _) h (fun _ _ ↦ norm_hat_le _ _) (fun _ ↦ band_im _ _ _)

omit [∀ ω, IsProbabilityMeasure (ρ ω)] in
theorem MeasurableHat.measurable_G (h : MeasurableHat ρ) (μ : Measure Ω) [SFinite μ] (m : ℕ) :
    Measurable (G (m := m) μ (fun ω ↦ hat (ρ ω))) :=
  RandomOscillation.measurable_G h

theorem G_mem (μ : Measure Ω) [IsProbabilityMeasure μ] (ρ : Ω → Measure ℝ)
    [∀ ω, IsProbabilityMeasure (ρ ω)] {m : ℕ} (ξ : Fin m → ℝ) :
    G μ (fun ω ↦ hat (ρ ω)) ξ ∈ Icc (0:ℝ) 1 :=
  ⟨G_nonneg _ _ _, G_le_one (fun _ _ ↦ norm_hat_le _ _) ξ⟩

/-- The conditional law of the scaled sum. -/
def scaled (μ ν : Measure ℝ) (t : ℝ) : Measure ℝ :=
  (μ.prod ν).map (fun z ↦ z.1 + t * z.2)

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

instance probability_scaled (t : ℝ) : IsProbabilityMeasure (scaled μ ν t) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : ℝ × ℝ ↦ z.1 + t * z.2) by fun_prop).aemeasurable).mpr inferInstance

theorem hat_scaled (t s : ℝ) : hat (scaled μ ν t) s = hat μ s * hat ν (t*s) := by
  rw [hat, scaled, integral_map (Measurable.aemeasurable (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have he (z : ℝ × ℝ) : -((z.1 + t * z.2) * s) = -(z.1*s) + -(z.2*(t*s)) := by ring
  simp_rw [he, wave_add]
  exact integral_prod_mul (fun y ↦ wave (-(y*s))) (fun y ↦ wave (-(y*(t*s))))

omit [∀ ω, IsProbabilityMeasure (ρ ω)] in
theorem measurableHat_scaled {Ω' : Type*} [MeasurableSpace Ω'] {ρ' : Ω' → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (ρ ω)] [∀ ω, IsProbabilityMeasure (ρ' ω)]
    (h : MeasurableHat ρ) (h' : MeasurableHat ρ') (t : ℝ) :
    MeasurableHat (fun z : Ω × Ω' ↦ scaled (ρ z.1) (ρ' z.2) t) := by
  change Measurable fun z : (Ω × Ω') × ℝ ↦ hat (scaled (ρ z.1.1) (ρ' z.1.2) t) z.2
  simp_rw [hat_scaled]
  unfold MeasurableHat at h h'
  exact (h.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (h'.comp (measurable_fst.snd.prodMk (measurable_const.mul measurable_snd)))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem scaled_support (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (t : ℝ) :
    (scaled μ ν t).support ⊆ (fun z : ℝ × ℝ ↦ z.1 + t * z.2) '' (μ.support ×ˢ ν.support) := by
  have hc : Continuous (fun z : ℝ × ℝ ↦ z.1 + t * z.2) := by fun_prop
  apply Measure.support_subset_of_isClosed ((hμ.prod hν).image hc).isClosed
  refine ae_map_iff hc.measurable.aemeasurable
    ((hμ.prod hν).image hc).measurableSet |>.mpr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.support_mem_ae (μ := μ)),
    Measure.quasiMeasurePreserving_snd.ae (Measure.support_mem_ae (μ := ν))] with z hz hz'
  exact mem_image_of_mem _ (show z ∈ μ.support ×ˢ ν.support from ⟨hz,hz'⟩)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem compact_scaled_support (hμ : IsCompact μ.support) (hν : IsCompact ν.support) (t : ℝ) :
    IsCompact (scaled μ ν t).support :=
  ((hμ.prod hν).image (show Continuous (fun z : ℝ × ℝ ↦ z.1 + t * z.2) by fun_prop)).of_isClosed_subset
    Measure.isClosed_support (scaled_support hμ hν t)

theorem hat_slope {B : ℝ} (hv : ∀ y ∈ ν.support, ‖y‖ ≤ B) (t u s : ℝ) :
    ‖hat ν (t*s) - hat ν (u*s)‖ ≤ 2 * Real.pi * B * |t-u| * |s| := by
  have hi (v : ℝ) : Integrable (fun y ↦ wave (-(y*v))) ν :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (by simp)
  rw [hat, hat, ← integral_sub (hi _) (hi _)]
  have h : ∀ᵐ y ∂ν, ‖wave (-(y*(t*s))) - wave (-(y*(u*s)))‖ ≤
      2 * Real.pi * B * |t-u| * |s| := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy
    refine (wave_lipschitz _ _).trans ?_
    rw [show -(y*(t*s)) - -(y*(u*s)) = -(y*(t-u)*s) by ring, abs_neg, abs_mul, abs_mul,
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by simpa using hv y hy) (by positivity)) (abs_nonneg _))
      (abs_nonneg _)
  simpa using norm_integral_le_of_norm_le_const h

theorem scaled_lipschitz (μ : Measure ℝ) [IsProbabilityMeasure μ] (hν : IsCompact ν.support) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n x y t u,
      ‖band (scaled μ ν t) n x - band (scaled μ ν u) n y‖ ≤ L * 4 ^ n * (|x-y| + |t-u|) := by
  obtain ⟨B,hB,hv⟩ := hν.isBounded.exists_pos_norm_le
  refine ⟨16 * Real.pi * (1+B), by positivity, ?_⟩
  intro n x y t u
  refine (norm_band_sub_le (D := 2 * Real.pi * B * |t-u|) (by positivity) ?_ n x y).trans ?_
  · intro s
    rw [hat_scaled, hat_scaled, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_hat_le _ _)).trans (hat_slope hv t u s)
  · linarith [show 0 ≤ 16 * Real.pi * B * 4 ^ n * |x-y| by positivity,
      show 0 ≤ 16 * Real.pi * 4 ^ n * |t-u| by positivity]

end BeyondBox.ProductDensity
