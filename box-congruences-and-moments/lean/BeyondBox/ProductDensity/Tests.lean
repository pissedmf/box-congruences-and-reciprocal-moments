module

public import BeyondBox.ProductDensity.Bands
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Testing the dyadic sum against a smooth compactly supported function
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Topology FourierTransform ContDiff

def cut (n : ℕ) : Set ℝ := Icc (-(2 ^ n)) (2 ^ n)

def truncated (μ : Measure ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ t in cut n, wave (x*t) * hat μ t

theorem compact_cut (n : ℕ) : IsCompact (cut n) := isCompact_Icc

theorem cut_mono : Monotone cut := by
  intro n k h
  have hp : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  exact Icc_subset_Icc (neg_le_neg hp) hp

theorem cut_cover : (⋃ n, cut n) = univ := by
  exact iUnion_eq_univ_iff.mpr fun x ↦ by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| (show (1:ℝ) < 2 by norm_num)
    exact ⟨n, abs_le.mp hn.le⟩

private theorem cut_succ (n : ℕ) : cut (n+1) = cut n ∪ freq (2^n) := by
  ext t
  simp only [cut, freq, mem_Icc, mem_union, mem_ofPred_eq, ← abs_le, pow_succ']
  have : 0 ≤ (2 : ℝ)^n := by positivity
  constructor
  · intro h
    exact (le_total |t| (2^n)).imp id (fun h' ↦ ⟨h',h⟩)
  · rintro (h|h)
    · linarith
    · exact h.2

private theorem cut_disjoint (n : ℕ) : AEDisjoint volume (cut n) (freq (2^n)) := by
  apply measure_mono_null (t := {-(2^n : ℝ), (2^n : ℝ)})
  · intro t ht
    have he := le_antisymm (abs_le.mpr ht.1) ht.2.1
    rcases le_total 0 t with h|h
    · exact Or.inr (by rw [abs_of_nonneg h] at he; exact he)
    · exact Or.inl (by rw [abs_of_nonpos h] at he; linarith)
  · exact (Set.finite_singleton _ |>.insert _).measure_zero _

@[fun_prop] theorem continuous_truncated (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : Continuous (truncated μ n) := by
  have : IsFiniteMeasure (volume.restrict (cut n)) :=
    isFiniteMeasure_restrict.mpr (compact_cut n).measure_lt_top.ne
  unfold truncated
  refine continuous_of_dominated (bound := fun _ ↦ 1) (fun _ ↦ ?_) (fun _ ↦ ?_)
    (integrable_const _) (ae_of_all _ fun _ ↦ ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · refine ae_of_all _ fun t ↦ ?_
    rw [norm_mul, norm_wave, one_mul]
    exact norm_hat_le μ t
  · fun_prop

theorem truncated_succ (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    truncated μ (n+1) x = truncated μ n x + band μ n x := by
  simp only [truncated, band, cut_succ]
  exact setIntegral_union₀ (cut_disjoint n) (measurableSet_freq _).nullMeasurableSet
    (ContinuousOn.integrableOn_compact (compact_cut n) (by fun_prop))
    (ContinuousOn.integrableOn_compact (compact_freq _) (by fun_prop))

private theorem flip_cut (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    {φ : ℝ → ℂ} (hφ : Integrable φ) :
    (∫ x, truncated μ n x * φ x) = ∫ t in cut n, hat μ t * 𝓕⁻ φ t := by
  have hh : Integrable (hat μ) (volume.restrict (cut n)) :=
    (continuous_hat μ).continuousOn.integrableOn_compact (compact_cut n)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := -(LinearMap.mul ℝ ℝ).flip) Real.continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ ↦ -(p.2 * p.1)) by fun_prop) hh hφ
  change (∫ x, (∫ t in cut n, wave (- -(x*t)) * hat μ t) * φ x) =
    ∫ t in cut n, hat μ t * (∫ x, wave (- -(x*t)) * φ x) at h
  simpa only [truncated, neg_neg, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq,
    mul_neg, Circle.smul_def, smul_eq_mul, wave] using h

private theorem flip_law (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ψ : ℝ → ℂ} (hψ : Integrable ψ) :
    (∫ t, hat μ t * ψ t) = ∫ y, 𝓕 ψ y ∂μ := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := LinearMap.mul ℝ ℝ) Real.continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ ↦ p.1 * p.2) by fun_prop)
    (integrable_const (μ := μ) (1:ℂ)) hψ
  change (∫ t, (∫ y, wave (-(y*t)) * 1 ∂μ) * ψ t) =
    ∫ y, (1:ℂ) * (∫ t, wave (-(y*t)) * ψ t) ∂μ at h
  simp only [mul_one, one_mul] at h
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [Real.fourier_real_eq]
  simp_rw [mul_comm y, Circle.smul_def, smul_eq_mul, wave]

/-- The bounded truncations converge as distributions. No Fourier decay assumption
on the measure is required here. -/
theorem truncation_tests (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n ↦ ∫ x, truncated μ n x * φ x) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let Φ := hc.toSchwartzMap hφ
  have h₁ : Integrable φ := Φ.integrable
  have h₂ : Integrable (𝓕⁻ φ) := by
    change Integrable (𝓕⁻ (Φ : ℝ → ℂ)) volume
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ Φ).integrable
  have h₃ : Integrable (𝓕 φ) := (𝓕 Φ).integrable
  have h : Integrable (fun t ↦ hat μ t * 𝓕⁻ φ t) := by
    refine h₂.norm.mono' ((continuous_hat μ).aestronglyMeasurable.mul h₂.1) ?_
    refine ae_of_all _ fun t ↦ ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_hat_le _ _)
  have ht := tendsto_setIntegral_of_monotone (fun n ↦ (compact_cut n).measurableSet)
    cut_mono (h.integrableOn (s := ⋃ n, cut n))
  rw [cut_cover, setIntegral_univ, flip_law μ h₂, hφ.continuous.fourier_fourierInv_eq h₁ h₃] at ht
  simp_rw [flip_cut μ _ h₁]
  exact ht

end BeyondBox.ProductDensity
