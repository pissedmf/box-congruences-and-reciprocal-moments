module

public import BeyondBox.DivisorProfile.Bands
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A positive compactly supported smoothing kernel
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

open scoped SchwartzMap FourierTransform

def bump : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

def kernel (x : ℝ) := bump.normed volume x

theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x := bump.nonneg_normed _

theorem kernel_zero {x : ℝ} (h : 1 ≤ |x|) : kernel x = 0 := by
  by_contra hn
  have ht : x ∈ Function.support (bump.normed volume) := hn
  rw [bump.support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  exact (not_lt_of_ge h) ht

theorem kernel_integral : ∫ x, kernel x = 1 := bump.integral_normed

theorem kernel_integrable : Integrable kernel := bump.integrable_normed

@[fun_prop] theorem continuous_kernel : Continuous kernel := bump.continuous_normed

def wave : 𝓢(ℝ,ℂ) :=
  (bump.hasCompactSupport_normed (μ := volume) |>.comp_left
    (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff_normed)

def phi : 𝓢(ℝ,ℂ) := 𝓕 wave

theorem phi_integrable : Integrable phi := phi.integrable

theorem phi_moment (m : ℕ) : Integrable (fun t : ℝ => |t| ^ m * ‖phi t‖) := by
  simpa only [Real.norm_eq_abs] using phi.integrable_pow_mul volume m

theorem fourier_formula (f : ℝ → ℂ) (u : ℝ) :
    𝓕 f u = ∫ t, phase (-u*t) * f t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  unfold phase
  push_cast
  ring_nf

theorem phi_formula (u : ℝ) : phi u = ∫ t, phase (-u*t) * kernel t :=
  fourier_formula wave u

theorem inv_formula (x : ℝ) : (kernel x : ℂ) = ∫ t, phase (x*t) * phi t := by
  have h : (𝓕⁻ (phi : ℝ → ℂ)) x = wave x := by
    rw [← SchwartzMap.fourierInv_coe]
    simp [phi]
  rw [Real.fourierInv_eq_fourier_neg, fourier_formula, neg_neg] at h
  exact h.symm

def scaled (l x : ℝ) := l⁻¹ * kernel (x / l)
theorem scaled_nonneg {l : ℝ} (hl : 0 < l) (x : ℝ) : 0 ≤ scaled l x :=
  mul_nonneg (inv_nonneg.mpr hl.le) (kernel_nonneg _)

theorem scaled_zero {l x : ℝ} (hl : 0 < l) (h : l ≤ |x|) : scaled l x = 0 := by
  have h' : 1 ≤ |x/l| := by rw [abs_div, abs_of_pos hl, le_div_iff₀ hl, one_mul]; exact h
  rw [scaled, kernel_zero h', mul_zero]

@[fun_prop] theorem continuous_scaled (l : ℝ) : Continuous (scaled l) := by
  unfold scaled
  fun_prop

theorem scaled_integrable {l : ℝ} (hl : 0 < l) : Integrable (scaled l) :=
  (kernel_integrable.comp_div hl.ne').const_mul _

theorem scaled_integral {l : ℝ} (hl : 0 < l) : ∫ x, scaled l x = 1 := by
  unfold scaled
  rw [integral_const_mul, Measure.integral_comp_div, kernel_integral, smul_eq_mul,
    abs_of_pos hl, mul_one, inv_mul_cancel₀ hl.ne']

theorem scaled_inversion {l : ℝ} (hl : 0 < l) (x : ℝ) :
    (scaled l x : ℂ) = ∫ t, phase (x*t) * phi (l*t) := by
  rw [scaled, Complex.ofReal_mul, inv_formula, ← Complex.real_smul,
    ← abs_of_pos (inv_pos.mpr hl), ← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with t
  rw [show x / l * (l*t) = x*t by field_simp]

end BeyondBox.DivisorProfile
