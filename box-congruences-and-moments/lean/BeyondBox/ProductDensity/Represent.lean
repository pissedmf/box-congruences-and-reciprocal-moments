module

public import BeyondBox.ProductDensity.Smooth
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Continuous representatives, intervals and global regularity
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Topology

/-- A global real Hölder representative of the density. -/
def HolderDensity (μ : Measure ℝ) (α : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * |x - y| ^ α

def HasInterval (s : Set ℝ) : Prop := ∃ a b : ℝ, a < b ∧ Icc a b ⊆ s

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℝ}

private theorem near_Icc {x : ℝ} {s : Set ℝ} (h : s ∈ 𝓝 x) :
    ∃ b, x < b ∧ Icc x b ⊆ s := by
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨x + δ / 2, by linarith, ?_⟩
  intro y hy
  apply hs
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

omit [IsFiniteMeasure μ] in
theorem Represents.nonneg (h : Represents μ f) (x : ℝ) : 0 ≤ f x := by
  by_contra! hx
  obtain ⟨b, hb, hneg⟩ := near_Icc
    (h.continuous.continuousAt (gt_mem_nhds (show f x < f x / 2 by linarith)))
  have hn : ∫ y in Icc x b, f y ≤ ∫ _y in Icc x b, f x / 2 := by
    exact setIntegral_mono_on h.continuous.continuousOn.integrableOn_Icc
      continuous_const.continuousOn.integrableOn_Icc measurableSet_Icc
      fun _ hy ↦ le_of_lt (hneg hy)
  rw [← h.on_Icc hb.le, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hb.le] at hn
  exact not_lt_of_ge (measureReal_nonneg.trans hn)
    (mul_neg_of_pos_of_neg (sub_pos.mpr hb) (by linarith))

theorem Represents.withDensity_eq (h : Represents μ f) :
    μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  refine Measure.ext_of_Icc _ _ fun a b hab ↦ ?_
  rw [withDensity_apply _ measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal h.continuous.continuousOn.integrableOn_Icc
      (ae_of_all _ h.nonneg), ← h.on_Icc hab, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem Represents.mem_support (h : Represents μ f) {x : ℝ} (hx : 0 < f x) :
    x ∈ μ.support := by
  rw [Measure.mem_support_iff_forall]
  intro s hs
  obtain ⟨b, hb, hpos⟩ := near_Icc (inter_mem hs
    (h.continuous.continuousAt (lt_mem_nhds (show f x / 2 < f x by linarith))))
  have hn : (∫ _y in Icc x b, f x / 2) ≤ ∫ y in Icc x b, f y := by
    exact setIntegral_mono_on continuous_const.continuousOn.integrableOn_Icc
      h.continuous.continuousOn.integrableOn_Icc measurableSet_Icc
      fun _ hy ↦ le_of_lt (hpos hy).2
  rw [← h.on_Icc hb.le, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hb.le] at hn
  have hp := (mul_pos (sub_pos.mpr hb) (show 0 < f x / 2 by positivity)).trans_le hn
  exact (pos_of_ne_zero ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp hp.ne')).trans_le
    (measure_mono fun _ hy ↦ (hpos hy).1)

theorem Represents.zero_off (h : Represents μ f) {x : ℝ} (hx : x ∉ μ.support) : f x = 0 :=
  (not_lt.mp (fun hpos ↦ hx (h.mem_support hpos))).antisymm (h.nonneg x)

omit [IsFiniteMeasure μ] in
theorem Represents.interval [IsProbabilityMeasure μ] (h : Represents μ f) :
    HasInterval μ.support := by
  have hex : ∃ x, 0 < f x := by
    by_contra! hf
    have he : f = fun _ ↦ 0 := funext fun x ↦ (hf x).antisymm (h.nonneg _)
    have hh := h.withDensity_eq
    simp [he] at hh
    exact (show μ ≠ 0 from NeZero.ne _) hh
  obtain ⟨x, hx⟩ := hex
  obtain ⟨b, hb, hs⟩ := near_Icc (h.continuous.continuousAt (lt_mem_nhds hx))
  exact ⟨x, b, hb, fun _ hy ↦ h.mem_support (hs hy)⟩

/-- Local Hölder control globalizes by clipping coordinates just outside the support. -/
theorem Represents.globalize {α : ℝ} (hα : 0 ≤ α) (h : Represents μ f)
    (hbound : ∃ B : ℝ, ∀ x ∈ μ.support, |x| ≤ B)
    (hlocal : ∀ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : ℝ, |x| ≤ A → |y| ≤ A → |f x - f y| ≤ C * |x-y| ^ α) :
    HolderDensity μ α := by
  obtain ⟨B, hB⟩ := hbound
  obtain ⟨A, hA⟩ := exists_nat_gt B
  obtain ⟨C, hC, hL⟩ := hlocal A
  let p (x : ℝ) := max (-(A:ℝ)) (min A x)
  have h₀ : 0 ≤ (A:ℝ) := by positivity
  have hp (x : ℝ) : |p x| ≤ A :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ho (x : ℝ) (hx : (A:ℝ) ≤ |x|) : f x = 0 :=
    h.zero_off fun hmem ↦ (hB x hmem).not_gt (hA.trans_le hx)
  have he (x : ℝ) : f x = f (p x) := by
    by_cases hx : |x| ≤ A
    · unfold p
      rw [min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
    rw [ho x (le_of_not_ge hx), ho (p x)]
    unfold p
    rw [not_le, lt_abs] at hx
    rcases hx with h'|h'
    · rw [min_eq_left h'.le, max_eq_right (by linarith), abs_of_nonneg h₀]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg, abs_of_nonneg h₀]
  have hlip (x y : ℝ) : |p x - p y| ≤ |x-y| := by
    unfold p
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl)
    simp
  refine ⟨f, h.continuous, h.nonneg, h.withDensity_eq, C, hC, ?_⟩
  intro x y
  rw [he x, he y]
  exact (hL (p x) (p y) (hp x) (hp y)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hlip x y) hα) hC)

end BeyondBox.ProductDensity
