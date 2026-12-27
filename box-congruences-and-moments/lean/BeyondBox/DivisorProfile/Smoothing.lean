module

public import BeyondBox.DivisorProfile.Kernel
public import BeyondBox.DivisorProfile.Law

/-!
# Fourier comparison for the mollified density
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Finset
open scoped Classical

namespace BeyondBox.DivisorProfile

section

def smooth (ν : Measure ℝ) (l x : ℝ) := ∫ y, scaled l (x-y) ∂ν

def avgCut (m : ℕ) (F : ℝ → ℂ) (l x : ℝ) : ℂ :=
  ∫ s, (kernel s : ℂ) * cut m F (x-l*s)

theorem smooth_fourier (ν : Measure ℝ) [IsProbabilityMeasure ν] {l : ℝ} (hl : 0 < l)
    (x : ℝ) : (smooth ν l x : ℂ) = ∫ t, transform ν t * phase (t*x) * phi (l*t) := by
  unfold smooth
  rw [← integral_complex_ofReal]
  simp_rw [scaled_inversion hl]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards with t
    unfold transform
    rw [← integral_mul_const, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    rw [← phase_add, show -t*y + t*x = (x-y)*t by ring]
  · refine ((phi_integrable.comp_mul_left' hl.ne').norm.comp_snd ν).mono' ?_ ?_
    · have hc := phi.continuous
      exact (show Continuous (fun p : ℝ × ℝ => phase ((x-p.1)*p.2) * phi (l*p.2))
        by fun_prop).aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.uncurry, norm_mul, norm_phase, one_mul, le_rfl]

theorem avgCut_fourier (m : ℕ) {F : ℝ → ℂ} (hF : Continuous F) (h : ∀ t, ‖F t‖ ≤ 1)
    (l x : ℝ) : avgCut m F l x =
      ∫ t in lowSet m, F t * phase (t*x) * phi (l*t) := by
  unfold avgCut cut
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards with t
    rw [phi_formula, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    rw [show t*(x-l*s) = t*x + -(l*t)*s by ring, phase_add]
    ring
  · have : IsFiniteMeasure (volume.restrict (lowSet m)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    refine (kernel_integrable.comp_fst (volume.restrict (lowSet m))).mono' ?_ ?_
    · exact (show Continuous (fun p : ℝ × ℝ =>
        (kernel p.1 : ℂ) * (F p.2 * phase (p.2*(x-l*p.1)))) by fun_prop).aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.uncurry, norm_mul, norm_phase, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _)]
      exact mul_le_of_le_one_right (kernel_nonneg _) (h _)

def moment (m : ℕ) := ∫ t : ℝ, |t| ^ m * ‖phi t‖

theorem moment_nonneg (d : ℕ) : 0 ≤ moment d :=
  integral_nonneg fun _ => by positivity

theorem phi_tail {l T : ℝ} (hl : 0 < l) (hT : 0 < T) (m d : ℕ)
    (hm : T ≤ 2^m) :
    (∫ t in (lowSet m)ᶜ, ‖phi (l*t)‖) ≤ l⁻¹ * moment d / (l*T)^d := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
  let W (t : ℝ) := |t| ^ d * ‖phi t‖
  have hw : Integrable fun t => W (l*t) := (phi_moment d).comp_mul_left' hl.ne'
  have hsw : Integrable (fun t => (l*T)^d * ‖phi (l*t)‖) :=
    (phi_integrable.comp_mul_left' hl.ne').norm.const_mul _
  have hsm : MeasurableSet (lowSet m) := measurableSet_Icc
  refine (setIntegral_mono_on hsw.integrableOn hw.integrableOn hsm.compl ?_).trans ?_
  · intro t ht
    have htl : T ≤ |t| := hm.trans (le_of_not_ge fun h => ht ((mem_lowSet m).2 h))
    unfold W
    rw [abs_mul, abs_of_pos hl]
    gcongr
  · refine (setIntegral_le_integral hw (Eventually.of_forall fun _ => by unfold W; positivity)).trans ?_
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hl), smul_eq_mul]
    exact le_rfl

theorem smooth_avgCut_le (ν : Measure ℝ) [IsProbabilityMeasure ν] {l T : ℝ}
    (hl : 0 < l) (hT : 0 < T) (m d : ℕ) (hm : T ≤ 2^m) (x : ℝ) :
    ‖(smooth ν l x : ℂ) - avgCut m (transform ν) l x‖ ≤ l⁻¹ * moment d / (l*T)^d := by
  let F (t : ℝ) := transform ν t * phase (t*x) * phi (l*t)
  have hf (t : ℝ) : ‖F t‖ ≤ ‖phi (l*t)‖ := by
    unfold F
    rw [norm_mul, norm_mul, norm_phase, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_transform_le ν _)
  have hi : Integrable F := by
    have hc := phi.continuous
    refine (phi_integrable.comp_mul_left' hl.ne').norm.mono' ?_ (Eventually.of_forall hf)
    exact (show Continuous F by unfold F; fun_prop).aestronglyMeasurable
  rw [smooth_fourier ν hl, avgCut_fourier m (continuous_transform ν) (norm_transform_le ν)]
  change ‖(∫ t, F t) - ∫ t in lowSet m, F t‖ ≤ _
  rw [← integral_add_compl (show MeasurableSet (lowSet m) from measurableSet_Icc) hi,
    add_sub_cancel_left]
  exact (norm_integral_le_of_norm_le
    (phi_integrable.comp_mul_left' hl.ne').norm.integrableOn
    (Eventually.of_forall hf)).trans (phi_tail hl hT m d hm)

end

/-! ## Uniform comparison with each low-frequency truncation -/

section

theorem kernel_average_sub {g : ℝ → ℂ} (hg : Continuous g) {z : ℂ} {E : ℝ}
    (h : ∀ s : ℝ, |s| < 1 → ‖g s - z‖ ≤ E) :
    ‖(∫ s, (kernel s : ℂ) * g s) - z‖ ≤ E := by
  have hi : Integrable fun s => (kernel s : ℂ) * g s := by
    have hk : HasCompactSupport fun s => (kernel s : ℂ) :=
      (bump.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero
    exact (show Continuous fun s => (kernel s : ℂ) * g s by fun_prop).integrable_of_hasCompactSupport
      (hk.mul_right)
  have hz : ∫ s, (kernel s : ℂ) * z = z := by
    rw [integral_mul_const, integral_complex_ofReal, kernel_integral, Complex.ofReal_one, one_mul]
  conv_lhs => arg 1; rhs; rw [← hz]
  have hzz : Integrable fun s => (kernel s : ℂ) * z := kernel_integrable.ofReal.mul_const z
  rw [← integral_sub hi hzz]
  refine (norm_integral_le_of_norm_le (kernel_integrable.mul_const E) ?_).trans ?_
  · filter_upwards with s
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg _)]
    rcases lt_or_ge |s| 1 with hs|hs
    · exact mul_le_mul_of_nonneg_left (h _ hs) (kernel_nonneg _)
    · rw [kernel_zero hs, zero_mul, zero_mul]
  · rw [integral_mul_const, kernel_integral, one_mul]

theorem avgCut_compare {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (hG' : ∀ t, ‖G t‖ ≤ 1) {k m : ℕ} (hkm : k ≤ m) {ε d l : ℝ} (hl : 0 < l)
    (ht : ∑ j ∈ Ico k m, bandNorm j F ≤ ε)
    (hd : ∀ t, |t| ≤ 2^k → ‖F t - G t‖ ≤ d) (x : ℝ) :
    ‖avgCut m F l x - cut k G x‖ ≤ ε + 2 * 2^k * d + cutSlope k * l := by
  unfold avgCut
  refine kernel_average_sub ((continuous_cut _ hF).comp
    (show Continuous fun s => x - l*s by fun_prop)) ?_
  intro s hs
  have h₁ := (norm_cut_diff hkm hF (x-l*s)).trans ht
  have h₂ := norm_cut_sub_le k hF hG hd (x-l*s)
  have h₃ := cut_lipschitz k hG hG' (x-l*s) x
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos hl] at h₃
  have h₄ : cutSlope k * (l * |s|) ≤ cutSlope k * l :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hl.le hs.le) (cutSlope_nonneg k)
  have h₅ := dist_triangle (cut m F (x-l*s)) (cut k F (x-l*s)) (cut k G (x-l*s))
  have h₆ := dist_triangle (cut m F (x-l*s)) (cut k G (x-l*s)) (cut k G x)
  simp only [dist_eq_norm] at h₅ h₆
  exact h₆.trans (add_le_add (h₅.trans (add_le_add h₁ h₂)) (h₃.trans h₄))

theorem uniform_local_compare (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {G : ℝ → ℂ} (hG : Continuous G) (hG' : ∀ t, ‖G t‖ ≤ 1)
    {k m : ℕ} (hkm : k ≤ m) {ε d l T w : ℝ} (hl : 0 < l)
    (ht : ∑ j ∈ Ico k m, bandNorm j (transform ν) ≤ ε) (hg : Good k ε G)
    (hd : ∀ t, |t| ≤ 2^k → ‖transform ν t - G t‖ ≤ d)
    (hT : 0 < T) (hm : T ≤ 2^m) (q : ℕ)
    {x y : ℝ} (hy : |y-x| ≤ w+l) :
    |smooth ν l y - profile G x| ≤ l⁻¹ * moment q / (l*T)^q +
      (ε + 2 * 2^k * d + cutSlope k * l) + cutSlope k * (w+l) + ε := by
  have h₁ := smooth_avgCut_le ν hl hT m q hm y
  have h₂ := avgCut_compare (continuous_transform ν) hG hG' hkm hl ht hd y
  have h₃ := (cut_lipschitz k hG hG' y x).trans
    (mul_le_mul_of_nonneg_left hy (cutSlope_nonneg k))
  have h₄ := hg.close hG x
  rw [norm_sub_rev] at h₄
  change |(smooth ν l y : ℂ).re - (reconstruct G x).re| ≤ _
  refine (re_sub_le _ _).trans ?_
  rw [← dist_eq_norm]
  apply (dist_triangle _ (cut k G x) _).trans
  refine add_le_add ?_ (by rw [dist_eq_norm]; exact h₄)
  apply (dist_triangle _ (cut k G y) _).trans
  refine add_le_add ?_ (by rw [dist_eq_norm]; exact h₃)
  apply (dist_triangle _ (avgCut m (transform ν) l y) _).trans
  rw [dist_eq_norm, dist_eq_norm]
  exact add_le_add h₁ h₂

end

end BeyondBox.DivisorProfile
