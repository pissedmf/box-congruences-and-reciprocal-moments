module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Identification of interval masses by smooth approximation
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Topology ContDiff

/-- A continuous representative, characterized by integrals over all compact intervals. -/
structure Represents (μ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  on_Icc : ∀ ⦃a b : ℝ⦄, a ≤ b → μ.real (Icc a b) = ∫ x in Icc a b, f x

private theorem cutoff_approx {a b : ℝ} (hab : a ≤ b) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n)) ∧
      (∀ n x, |φ n x| ≤ (Icc (a-1) (b+1)).indicator (fun _ ↦ (1:ℝ)) x) ∧
      ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 ((Icc a b).indicator (fun _ ↦ (1:ℝ)) x)) := by
  let ε := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have he₁ (n : ℕ) : ε n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he₀ : Tendsto ε atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose φ hd hc _hsub hlo hup _hint using fun n ↦
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo
      (a := a - ε n) (d := b + ε n) (by linarith [he n]) hab (by linarith [he n])
  have hlo' (n : ℕ) (x : ℝ) : 0 ≤ φ n x :=
    le_trans (by simp only [indicator, Pi.one_apply]; split <;> simp) (hlo n x)
  have hout (n : ℕ) (x : ℝ) (hx : x ∉ Ioo (a - ε n) (b + ε n)) : φ n x = 0 := by
    exact (show φ n x ≤ 0 by simpa only [indicator_of_notMem hx] using hup n x).antisymm (hlo' n x)
  have hle (n : ℕ) (x : ℝ) : φ n x ≤ 1 := by
    refine (hup n x).trans ?_
    simp only [indicator, Pi.one_apply]
    split <;> simp
  refine ⟨φ, fun n ↦ ⟨hd n, hc n⟩, ?_, ?_⟩
  · intro n x
    rw [abs_of_nonneg (hlo' n x)]
    by_cases h : x ∈ Icc (a-1) (b+1)
    · rw [indicator_of_mem h]
      exact hle n x
    rw [indicator_of_notMem h, hout n x (fun hx ↦ h ⟨by linarith [hx.1, he₁ n],
      by linarith [hx.2, he₁ n]⟩)]
  · intro x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx]
      exact Eventually.of_forall fun n ↦ le_antisymm
        (by simpa only [indicator_of_mem hx, Pi.one_apply] using hlo n x) (hle n x)
    rw [indicator_of_notMem hx]
    rcases not_and_or.mp (show ¬(a ≤ x ∧ x ≤ b) from hx) with hl | hr
    · filter_upwards [he₀.eventually (gt_mem_nhds (sub_pos.mpr (not_le.mp hl)))] with n hn
      exact (hout n x (fun h ↦ by linarith [h.1])).symm
    · filter_upwards [he₀.eventually (gt_mem_nhds (sub_pos.mpr (not_le.mp hr)))] with n hn
      exact (hout n x (fun h ↦ by linarith [h.2])).symm

private theorem tendsto_cutoff (μ : Measure ℝ) [IsLocallyFiniteMeasure μ]
    {a b : ℝ} {φ : ℕ → ℝ → ℝ} (hd : ∀ n, ContDiff ℝ ∞ (φ n) ∧ HasCompactSupport (φ n))
    (hb : ∀ n x, |φ n x| ≤ (Icc (a-1) (b+1)).indicator (fun _ ↦ (1:ℝ)) x)
    (ht : ∀ x, Tendsto (fun n ↦ φ n x) atTop (𝓝 ((Icc a b).indicator (fun _ ↦ (1:ℝ)) x)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n ↦ ∫ x, f x * φ n x ∂μ) atTop (𝓝 (∫ x in Icc a b, f x ∂μ)) := by
  rw [← integral_indicator measurableSet_Icc]
  refine tendsto_integral_of_dominated_convergence
    ((Icc (a-1) (b+1)).indicator (fun x ↦ |f x|))
    (fun n ↦ (hf.mul (hd n).1.continuous).aestronglyMeasurable)
    ((hf.abs.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc)
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg _)).trans ?_
    simp only [indicator]
    split <;> simp
  · by_cases hx : x ∈ Icc a b
    · simpa only [indicator_of_mem hx, mul_one] using (ht x).const_mul (f x)
    · simpa only [indicator_of_notMem hx, mul_zero] using (ht x).const_mul (f x)

theorem represents_of_smooth {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ} (hf : Continuous f)
    (htest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, f x * φ x) = ∫ x, φ x ∂μ) : Represents μ f := by
  refine ⟨hf, ?_⟩
  intro a b hab
  obtain ⟨φ, hd, hb, ht⟩ := cutoff_approx hab
  have h₁ := tendsto_cutoff μ hd hb ht (continuous_const (y := (1 : ℝ)))
  have h₂ := tendsto_cutoff volume hd hb ht hf
  simp only [one_mul, setIntegral_one_eq_measureReal] at h₁
  exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall
    fun n ↦ htest (φ n) (hd n).1 (hd n).2))

end BeyondBox.ProductDensity
