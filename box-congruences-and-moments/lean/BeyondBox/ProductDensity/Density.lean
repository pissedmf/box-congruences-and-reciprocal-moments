module

public import BeyondBox.ProductDensity.Reconstruct
public import BeyondBox.ProductDensity.Represent

/-!
# Identification of the Hölder density and the interval in its support
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Topology ContDiff

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ}

theorem Decay.truncated_bound (hm : 0 < m) (h : Decay m (band μ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (x : ℝ), |x| ≤ A → ‖truncated μ n x‖ ≤ C := by
  obtain ⟨C,hC,hC'⟩ := h.pieces hm A
  have hsum := ((summable_geometric_of_lt_one (ratio_pos m).le
    (ratio_lt_one hm)).mul_left C)
  have hq := ratio_pos m
  have hnn : ∀ i : ℕ, 0 ≤ C * ratio m ^ i := fun _ ↦ by positivity
  refine ⟨∑' i, C * ratio m ^ i, tsum_nonneg hnn, ?_⟩
  intro n x hx
  rw [truncated_sum]
  exact (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (fun i _ ↦ hC' i x hx)).trans
      (hsum.sum_le_tsum _ (fun i _ ↦ hnn i)))

theorem Decay.test (hm : 0 < m) (h : Decay m (band μ)) {φ : ℝ → ℂ}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, reconstruct μ x * φ x) = ∫ x, φ x ∂μ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.exists_norm_le
  obtain ⟨A, hA⟩ := exists_nat_gt R
  obtain ⟨C, _, hC⟩ := h.truncated_bound hm A
  refine tendsto_nhds_unique ?_ (truncation_tests μ hd hc)
  refine tendsto_integral_of_dominated_convergence (fun x ↦ C * ‖φ x‖)
    (fun n ↦ ((continuous_truncated μ n).mul hd.continuous).aestronglyMeasurable)
    ((hd.continuous.integrable_of_hasCompactSupport hc).norm.const_mul C)
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ (h.limit hm x).mul_const (φ x))
  rw [norm_mul]
  by_cases hx : x ∈ tsupport φ
  · exact mul_le_mul_of_nonneg_right (hC n x (by simpa using (hR x hx).trans hA.le))
      (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem Decay.represents (hm : 0 < m) (h : Decay m (band μ)) :
    Represents μ (fun x ↦ (reconstruct μ x).re) := by
  refine represents_of_smooth (Complex.continuous_re.comp (h.continuous hm)) ?_
  intro φ hd hc
  have h' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hd' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hd
  have hi : Integrable (fun x ↦ reconstruct μ x * Complex.ofRealCLM (φ x)) :=
    ((h.continuous hm).mul hd'.continuous).integrable_of_hasCompactSupport h'.mul_left
  have ht := h.test hm hd' h'
  have hreal := integral_re hi
  change (∫ x, reconstruct μ x * Complex.ofRealCLM (φ x)) = ∫ x, Complex.ofRealCLM (φ x) ∂μ at ht
  rw [ht] at hreal
  simpa [Function.comp_def, Complex.mul_re, integral_complex_ofReal] using hreal

/-- The exact Hölder exponent under a local dyadic bound. -/
theorem Decay.density (hm : 0 < m) (h : Decay m (band μ)) (hc : IsCompact μ.support) :
    HolderDensity μ (exponent m) ∧ HasInterval μ.support := by
  have hr := h.represents hm
  refine ⟨hr.globalize (exponent_pos _).le ?_ (h.local_holder hm), hr.interval⟩
  simpa only [Real.norm_eq_abs] using hc.isBounded.exists_norm_le

end BeyondBox.ProductDensity
