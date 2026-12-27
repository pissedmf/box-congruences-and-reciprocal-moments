module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Even moments of bands and the averaged Fourier integrand
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter
open scoped Classical

namespace BeyondBox.RandomOscillation

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {m : ℕ} {μ : Measure Ω} {ν : Measure ℝ}

/-- Modulus *after* averaging over a shared environment. -/
def G (μ : Measure Ω) (f : Ω → ℝ → ℂ) (ξ : Fin m → ℝ) : ℝ :=
  ‖∫ ω, ∏ i, f ω (ξ i) ∂μ‖

lemma norm_prod_le_one {ι : Type*} [Fintype ι] {f : ι → ℂ} (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∏ i, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h i)

lemma G_nonneg (μ : Measure Ω) (f : Ω → ℝ → ℂ) (ξ : Fin m → ℝ) :
    0 ≤ G μ f ξ := norm_nonneg _

lemma G_le_one [IsProbabilityMeasure μ] {f : Ω → ℝ → ℂ}
    (h : ∀ ω t, ‖f ω t‖ ≤ 1) (ξ : Fin m → ℝ) : G μ f ξ ≤ 1 := by
  have h1 := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => ∏ i, f ω (ξ i)) (C := 1)
    (Eventually.of_forall fun ω => norm_prod_le_one fun i => h ω (ξ i))
  simpa [G] using h1

lemma measurable_G [SFinite μ] {f : Ω → ℝ → ℂ} (h : Measurable (Function.uncurry f)) :
    Measurable (G (m := m) μ f) := by
  have ht : Measurable fun p : Ω × (Fin m → ℝ) => ∏ i, f p.1 (p.2 i) :=
    Finset.measurable_prod _ fun i _ =>
      h.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact ht.stronglyMeasurable.integral_prod_left'.measurable.norm

/-- Independence factorizes the averaged integrand for a scaled sum. -/
lemma G_prod [SFinite μ] {μ' : Measure Ω'} [SFinite μ'] (f : Ω → ℝ → ℂ)
    (g : Ω' → ℝ → ℂ) (t : ℝ) (ξ : Fin m → ℝ) :
    G (μ.prod μ') (fun p u => f p.1 u * g p.2 (t * u)) ξ =
    G μ f ξ * G μ' g (fun i => t * ξ i) := by
  simp only [G, prod_mul_distrib]
  rw [integral_prod_mul (fun ω => ∏ i, f ω (ξ i)) (fun ω => ∏ i, g ω (t * ξ i)),
    norm_mul]

lemma band_im_eq_zero (hν : MeasurePreserving (fun t : ℝ => -t) ν ν)
    {f : ℝ → ℂ} (hf : ∀ t, f (-t) = starRingEnd ℂ (f t)) :
    (∫ t, f t ∂ν).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← integral_conj]
  simp_rw [← hf]
  exact hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding f

lemma even_norm_pow (hm : Even m) {z : ℂ} (hz : z.im = 0) :
    ((‖z‖ ^ m : ℝ) : ℂ) = z ^ m := by
  have he : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  conv => lhs; rw [← he, Complex.norm_real, Real.norm_eq_abs, hm.pow_abs]
  rw [Complex.ofReal_pow, he]

/-- Fubini applies to the full product before taking moduli. There is no
independence requirement on the frequencies evaluated in one environment. -/
theorem moment_le_integral_G [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {φ : ℝ → ℂ} {f : Ω → ℝ → ℂ}
    (hm : Even m) (hφ : Measurable φ) (hφ1 : ∀ t, ‖φ t‖ = 1)
    (hf : Measurable (Function.uncurry f)) (hf1 : ∀ ω t, ‖f ω t‖ ≤ 1)
    (hr : ∀ ω, (∫ t, φ t * f ω t ∂ν).im = 0) :
    (∫ ω, ‖∫ t, φ t * f ω t ∂ν‖ ^ m ∂μ) ≤
      ∫ ξ : Fin m → ℝ, G μ f ξ ∂Measure.pi (fun _ => ν) := by
  let νm := Measure.pi (fun _ : Fin m => ν)
  let H (ω : Ω) (ξ : Fin m → ℝ) := ∏ i, φ (ξ i) * f ω (ξ i)
  have hmH : Measurable (Function.uncurry H) := by
    apply Finset.measurable_prod
    intro i _
    have hh : Measurable fun p : Ω × (Fin m → ℝ) => p.2 i :=
      (measurable_pi_apply i).comp measurable_snd
    exact (hφ.comp hh).mul (hf.comp (measurable_fst.prodMk hh))
  have hH : Integrable (Function.uncurry H) (μ.prod νm) := by
    refine Integrable.of_bound hmH.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro p
    apply norm_prod_le_one
    intro i
    rw [norm_mul, hφ1, one_mul]
    exact hf1 _ _
  have hex (ω : Ω) : ((‖∫ t, φ t * f ω t ∂ν‖ ^ m : ℝ) : ℂ) =
      ∫ ξ, H ω ξ ∂νm := by
    rw [even_norm_pow hm (hr ω)]
    simpa [H, νm] using (integral_fintype_prod_eq_pow (μ := ν) (ι := Fin m)
      (fun t => φ t * f ω t)).symm
  have hG (ξ : Fin m → ℝ) : ‖∫ ω, H ω ξ ∂μ‖ = G μ f ξ := by
    simp only [H, G, prod_mul_distrib, integral_const_mul, norm_mul, norm_prod, hφ1,
      prod_const_one, one_mul]
  calc
    _ ≤ ‖((∫ ω, ‖∫ t, φ t * f ω t ∂ν‖ ^ m ∂μ : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖∫ ξ, ∫ ω, H ω ξ ∂μ ∂νm‖ := by
      rw [← integral_complex_ofReal]
      simp_rw [hex]
      rw [integral_integral_swap hH]
    _ ≤ ∫ ξ, ‖∫ ω, H ω ξ ∂μ‖ ∂νm := norm_integral_le_integral_norm _
    _ = _ := by simp only [hG, νm]

end BeyondBox.RandomOscillation
