module

public import BeyondBox.ProductDensity.Converse
public import Mathlib.Algebra.Order.Field.Pointwise
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation and the first product
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set BeyondBox.RandomOscillation
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Pointwise

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Interval masses determine any continuous version of the density. -/
theorem HolderDensity.representative (h : HolderDensity μ α) :
    ∃ f, Represents μ f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |f x - f y| ≤ C * |x-y| ^ α := by
  obtain ⟨f,hf,hp,he,hl⟩ := h
  refine ⟨f, ⟨hf, ?_⟩, hl⟩
  intro a b _
  rw [he, Measure.real, withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc (ae_of_all _ hp),
    ENNReal.toReal_ofReal (integral_nonneg hp)]

theorem HolderDensity.interval (h : HolderDensity μ α) : HasInterval μ.support := by
  obtain ⟨_,hr,_⟩ := h.representative
  exact hr.interval

theorem HolderDensity.rescale (h : HolderDensity μ α) {a : ℝ} (ha : 0 < a) :
    HolderDensity (μ.map (fun x ↦ a*x)) α := by
  obtain ⟨f,hr,C,hC,hf⟩ := h.representative
  have hm : Measurable (fun x : ℝ ↦ a*x) := by fun_prop
  have : IsProbabilityMeasure (μ.map (fun x ↦ a*x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let g (x : ℝ) := a⁻¹ * f (a⁻¹*x)
  have hr' : Represents (μ.map (fun x ↦ a*x)) g := by
    refine ⟨continuous_const.mul (hr.continuous.comp (continuous_const.mul continuous_id)), ?_⟩
    intro b c hbc
    have hs : (fun x ↦ a*x) ⁻¹' Icc b c = Icc (a⁻¹*b) (a⁻¹*c) := by
      ext x
      simp only [mem_preimage, mem_Icc, inv_mul_le_iff₀ ha, le_inv_mul_iff₀ ha]
    unfold g
    rw [map_measureReal_apply hm measurableSet_Icc, hs,
      hr.on_Icc (mul_le_mul_of_nonneg_left hbc (by positivity)), integral_const_mul]
    have ht := Measure.setIntegral_comp_smul_of_pos volume f (Icc b c) (inv_pos.mpr ha)
    rw [LinearOrderedField.smul_Icc (inv_pos.mpr ha), Module.finrank_self,
      pow_one, inv_inv, smul_eq_mul] at ht
    change _ = a⁻¹ * ∫ x in Icc b c, f (a⁻¹ • x)
    rw [ht, inv_mul_cancel_left₀ ha.ne']
  refine ⟨g, hr'.continuous, hr'.nonneg, hr'.withDensity_eq,
    a⁻¹ * C * (a⁻¹ ^ α), by positivity, ?_⟩
  intro x y
  unfold g
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
  refine (mul_le_mul_of_nonneg_left (hf (a⁻¹*x) (a⁻¹*y)) (inv_pos.mpr ha).le).trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha), Real.mul_rpow (by positivity) (abs_nonneg _)]
  ring

variable {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (val : D ↪ ℝ) (ν : Measure (ℕ → D))

omit [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D] in
theorem project_shift (Y : ℕ → ℝ) (d : ℕ → D) :
    project val false (shift (path Y)) d = Y 0 * project val false (path (shift Y)) d := by
  simp only [project, weight, Bool.false_eq_true, ite_false, shift, path_shift,
    mul_left_comm _ (Y 0), tsum_mul_left]

theorem law_shift (Y : ℕ → ℝ) :
    law val ν false (shift (path Y)) =
      (law val ν false (path (shift Y))).map (fun x ↦ Y 0 * x) := by
  rw [law, law, Measure.map_map (by fun_prop) (measurable_project _ _ _)]
  exact congrArg (fun f ↦ ν.map f) (funext (project_shift val Y))

end BeyondBox.ProductDensity
