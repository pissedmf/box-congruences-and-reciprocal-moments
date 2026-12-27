module

public import BeyondBox.ProductDensity.Cylinder
public import BeyondBox.ProductDensity.Represent

/-!
# Critical and subcritical obstructions for images and bounded densities
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

/-- A bounded density only requires an essential bound. -/
def BoundedDensity (μ : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Measurable f ∧ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x ∂volume, f x ≤ B

theorem BoundedDensity.interval_bound {μ : Measure ℝ} (h : BoundedDensity μ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a b : ℝ, a ≤ b → μ.real (Icc a b) ≤ B * (b-a) := by
  obtain ⟨f,_,rfl,B,hB,hf⟩ := h
  refine ⟨B, hB, ?_⟩
  intro a b hab
  have hle : (∫⁻ x in Icc a b, ENNReal.ofReal (f x)) ≤
      ∫⁻ _x in Icc a b, ENNReal.ofReal B :=
    lintegral_mono_ae ((ae_restrict_of_ae hf).mono fun _ h ↦ ENNReal.ofReal_le_ofReal h)
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc] at hle
  rw [Measure.real, withDensity_apply _ measurableSet_Icc]
  exact (ENNReal.toReal_mono (by finiteness) hle).trans (le_of_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]))

theorem HolderDensity.bounded {μ : Measure ℝ} [IsFiniteMeasure μ] {α : ℝ}
    (h : HolderDensity μ α) (hc : IsCompact μ.support) : BoundedDensity μ := by
  obtain ⟨f,hf,hpos,he,_⟩ := h
  have hr : Represents μ f := by
    refine ⟨hf, ?_⟩
    intro a b _
    rw [he, Measure.real, withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hf.continuousOn.integrableOn_Icc (ae_of_all _ hpos),
      ENNReal.toReal_ofReal (integral_nonneg hpos)]
  obtain ⟨B,hB,hf'⟩ := (hc.image hf).isBounded.exists_pos_norm_le
  refine ⟨f, hf.measurable, he, B, hB.le, ae_of_all _ fun x ↦ ?_⟩
  by_cases hx : x ∈ μ.support
  · simpa only [Real.norm_of_nonneg (hpos x)] using hf' (f x) (mem_image_of_mem f hx)
  rw [hr.zero_off hx]
  exact hB.le

variable {P : ℕ → ℝ}

private theorem forced_zero {s r K : ℝ} (he : envelope s P = 0) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (h : ∀ k : ℕ, r ≤ K * (Real.exp (s*k) * tailSize P k)) : r = 0 := by
  rcases hK.eq_or_lt with rfl | hk
  · exact (show r ≤ 0 by simpa using h 0).antisymm hr
  have hh : r / K ≤ envelope s P :=
    le_ciInf fun k ↦ (div_le_iff₀' hk).mpr (h k)
  rw [he, div_le_iff₀ hk, zero_mul] at hh
  exact hh.antisymm hr

variable {D : Type*} [Fintype D] (val : D ↪ ℝ) (diff : Bool)

theorem cell_volume {k : ℕ} (w : Fin k → D) (P : ℕ → ℝ) :
    volume.real (cell val diff P w) = 4 * digitBound val * tailSize P k := by
  unfold cell
  rw [Real.volume_real_Icc_of_le (by
    have := digitBound_nonneg val
    have := tailSize_nonneg P k
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity)))]
  ring

theorem null_range [Nonempty D] (hP : Summable P)
    (he : envelope (Real.log (Fintype.card D)) P = 0) :
    volume (range (project val diff P)) = 0 := by
  apply (measureReal_eq_zero_iff (compact_range val diff hP).measure_lt_top.ne).mp
  have hcard : 0 < (Fintype.card D : ℝ) := by positivity
  refine forced_zero he measureReal_nonneg
    (show 0 ≤ 4 * digitBound val from mul_nonneg (by norm_num) (digitBound_nonneg _)) ?_
  intro k
  have hc : IsCompact (⋃ w : Fin k → D, cell val diff P w) :=
    isCompact_iUnion fun _ ↦ isCompact_Icc
  refine (measureReal_mono (range_covered val diff hP k) hc.measure_lt_top.ne).trans
    ((measureReal_iUnion_fintype_le _).trans (le_of_eq ?_))
  simp only [cell_volume, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  rw [mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log hcard]
  ring

theorem no_interval_of_null {s : Set ℝ} (hs : volume s = 0) : ¬ HasInterval s := by
  rintro ⟨a,b,hab,h⟩
  have hh := measure_mono_null h hs
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hh
  linarith

variable [MeasurableSpace D] [MeasurableSingletonClass D]

/-- This obstruction only needs one heavy word at each length. -/
theorem no_bounded_density (ν : Measure (ℕ → D)) [IsProbabilityMeasure ν]
    {s : ℝ} (hP : Summable P) (he : envelope s P = 0)
    (hw : ∀ k : ℕ, ∃ w : Fin k → D, Real.exp (-s*k) ≤ ν.real (cyl k w)) :
    ¬ BoundedDensity (law val ν diff P) := by
  intro hb
  obtain ⟨B,hB,hcell⟩ := hb.interval_bound
  have hD := digitBound_nonneg val
  have : (1:ℝ) = 0 := by
    refine forced_zero he zero_le_one (show 0 ≤ B * 4 * digitBound val by positivity) ?_
    intro k
    obtain ⟨w, hw'⟩ := hw k
    have hi : ν.real (cyl k w) ≤ (law val ν diff P).real (cell val diff P w) := by
      rw [law, cell, map_measureReal_apply (measurable_project _ _ _) measurableSet_Icc]
      exact measureReal_mono (fun _ hd ↦ cell_contains val diff hP w hd)
    have htail := tailSize_nonneg P k
    have hL := (hw'.trans hi).trans (hcell
      (center val diff P w - 2 * digitBound val * tailSize P k)
      (center val diff P w + 2 * digitBound val * tailSize P k)
      ((sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
    rw [neg_mul, Real.exp_neg] at hL
    exact ((inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mp hL).trans (le_of_eq (by ring))
  exact one_ne_zero this

end BeyondBox.ProductDensity
