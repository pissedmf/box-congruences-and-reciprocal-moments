module

public import BeyondBox.ProductDensity.Bands
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Measurable projected laws and deterministic band estimates
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

@[fun_prop] theorem measurable_path : Measurable path := by
  apply Measurable.of_eval
  intro n
  exact Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i

@[fun_prop] theorem measurable_weight (diff : Bool) (n : ℕ) :
    Measurable (fun P ↦ weight diff P n) := by
  cases diff <;> simp only [weight, Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

variable {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]

theorem measurable_cyl (n : ℕ) (w : Fin n → D) : MeasurableSet (cyl n w) := by
  simp only [cyl, ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ (measurableSet_singleton (w i)).preimage
    (measurable_pi_apply (i : ℕ))

variable [Fintype D]

theorem measurable_project_uncurry (val : D ↪ ℝ) (diff : Bool) :
    Measurable (Function.uncurry (project val diff)) := by
  have h : Measurable val := measurable_of_countable _
  unfold Function.uncurry project
  exact Measurable.tsum fun n ↦ (h.comp ((measurable_pi_apply n).comp measurable_snd)).mul
    ((measurable_weight diff n).comp measurable_fst)

@[fun_prop] theorem measurable_project (val : D ↪ ℝ) (diff : Bool) (P : ℕ → ℝ) :
    Measurable (project val diff P) :=
  (measurable_project_uncurry val diff).comp (measurable_const.prodMk measurable_id)

instance probability_law (val : D ↪ ℝ) (ν : Measure (ℕ → D)) [IsProbabilityMeasure ν]
    (diff : Bool) (P : ℕ → ℝ) : IsProbabilityMeasure (law val ν diff P) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_project val diff P).aemeasurable).mpr
    inferInstance

theorem hat_law (val : D ↪ ℝ) (ν : Measure (ℕ → D)) (diff : Bool) (P : ℕ → ℝ) (t : ℝ) :
    hat (law val ν diff P) t = ∫ d, wave (-(project val diff P d * t)) ∂ν := by
  rw [hat, law, integral_map (measurable_project val diff P).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]

theorem measurable_hat_law (val : D ↪ ℝ) (ν : Measure (ℕ → D)) [SFinite ν] (diff : Bool) :
    Measurable (Function.uncurry (fun P ↦ hat (law val ν diff P))) := by
  have hg : Measurable fun z : ((ℕ → ℝ) × ℝ) × (ℕ → D) ↦
      wave (-(project val diff z.1.1 z.2 * z.1.2)) :=
    continuous_wave.measurable.comp (((measurable_project_uncurry val diff).comp
      (measurable_fst.fst.prodMk measurable_snd)).mul measurable_fst.snd).neg
  change Measurable (fun z : (ℕ → ℝ) × ℝ ↦ hat (law val ν diff z.1) z.2)
  simp_rw [hat_law]
  exact (StronglyMeasurable.integral_prod_right' (ν := ν) hg.stronglyMeasurable).measurable

end BeyondBox.ProductDensity

open MeasureTheory Set Filter
open scoped Classical

namespace BeyondBox.ProductDensity

/-- Chord length is bounded by arc length. -/
theorem wave_lipschitz (x y : ℝ) :
    ‖wave x - wave y‖ ≤ 2 * Real.pi * |x - y| := by
  have he : (wave (x - y) - 1) * wave y = wave x - wave y := by
    rw [sub_mul, ← wave_add, sub_add_cancel, one_mul]
  rw [← he, norm_mul, norm_wave, mul_one, wave, Real.fourierChar_apply, mul_comm _ Complex.I]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using
    Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x-y))

theorem norm_band_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    ‖band μ n x‖ ≤ 4 * 2 ^ n := by
  refine (norm_setIntegral_le_of_norm_le_const (C := 1)
    (compact_freq (2 ^ n)).measure_lt_top (fun t _ ↦ ?_)).trans ?_
  · rw [norm_mul, norm_wave, one_mul]
    exact norm_hat_le _ _
  · simpa using volume_freq_le (R := 2 ^ n) (by positivity)

/-- Truncated inversion at the lowest frequencies. -/
def low (μ : Measure ℝ) (x : ℝ) : ℂ :=
  ∫ t in Icc (-1 : ℝ) 1, wave (x * t) * hat μ t

theorem norm_truncation_sub_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {R D : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hhat : ∀ t, ‖hat μ t - hat ν t‖ ≤ D * |t|)
    {s : Set ℝ} (hs : IsCompact s) (hs' : s ⊆ Icc (-(2 * R)) (2 * R)) (x y : ℝ) :
    ‖(∫ t in s, wave (x * t) * hat μ t) - (∫ t in s, wave (y * t) * hat ν t)‖ ≤
      8 * (2 * Real.pi * |x-y| + D) * R ^ 2 := by
  have he : ∀ (z : ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      IntegrableOn (fun t ↦ wave (z * t) * hat ρ t) s :=
    fun z ρ _ ↦ ContinuousOn.integrableOn_compact hs (by fun_prop)
  rw [← integral_sub (he x μ) (he y ν)]
  have hvol : volume.real s ≤ 4 * R := by
    refine (measureReal_mono hs' isCompact_Icc.measure_lt_top.ne).trans ?_
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    linarith
  refine (norm_setIntegral_le_of_norm_le_const (C := (2 * Real.pi * |x-y| + D) * (2 * R))
    hs.measure_lt_top (fun t ht ↦ ?_)).trans ?_
  · rw [show wave (x*t) * hat μ t - wave (y*t) * hat ν t =
        (wave (x*t) - wave (y*t)) * hat μ t + wave (y*t) * (hat μ t - hat ν t) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_wave, one_mul]
    have hw := wave_lipschitz (x*t) (y*t)
    rw [← sub_mul, abs_mul, ← mul_assoc] at hw
    calc
      _ ≤ 2 * Real.pi * |x - y| * |t| * 1 + D * |t| :=
        add_le_add (mul_le_mul hw (norm_hat_le μ t) (by positivity) (by positivity)) (hhat t)
      _ ≤ _ := by
        rw [mul_one, ← add_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr (hs' ht)) (by positivity)
  · exact (mul_le_mul_of_nonneg_left hvol (by positivity)).trans (le_of_eq (by ring))

theorem norm_band_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ} (hD : 0 ≤ D) (hhat : ∀ t, ‖hat μ t - hat ν t‖ ≤ D * |t|)
    (n : ℕ) (x y : ℝ) :
    ‖band μ n x - band ν n y‖ ≤ 8 * (2 * Real.pi * |x-y| + D) * 4 ^ n := by
  have he := norm_truncation_sub_le (R := 2 ^ n) (by positivity) hD hhat (compact_freq _)
    (freq_subset _) x y
  rw [← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num] at he
  exact he

theorem norm_low_sub_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (x y : ℝ) :
    ‖low μ x - low μ y‖ ≤ 16 * Real.pi * |x-y| := by
  have he := norm_truncation_sub_le (μ := μ) (ν := μ) (R := 1) (by norm_num)
    (D := 0) le_rfl (by simp) (s := Icc (-1 : ℝ) 1) isCompact_Icc
    (Icc_subset_Icc (by norm_num) (by norm_num)) x y
  exact he.trans (le_of_eq (by ring))

end BeyondBox.ProductDensity
