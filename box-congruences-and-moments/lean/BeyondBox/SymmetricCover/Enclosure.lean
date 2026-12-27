module

public import BeyondBox.SymmetricCover.PowerSaving
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rational endpoints from finite enclosures and a logarithmic tail
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

/-- These are the finite arithmetic inputs to the interval calculation. -/
def realInterval : Set ℝ := Icc 2.49673474882135658 2.49673474882135659
def adjustedInterval : Set ℝ := Icc 35.48487840710380281 35.48487840710380282
def claimedInterval : Set ℝ := Ioo 22.149082244179161 22.149082244179179

theorem radius_claim {x : ℝ} (h : x ∈ claimedInterval) :
    |x - 22.14908224417917| < 9 / (10 : ℝ) ^ 15 := by
  obtain ⟨h₁, h₂⟩ := h
  rw [abs_lt]
  constructor <;> linarith

theorem tail_range {T : ℝ} (ht : 0 < T) (he : |Real.log T| ≤ 1 / (10 : ℝ) ^ 22) :
    T ∈ Icc 0.999999999999999999999 1.000000000000000000001 := by
  obtain ⟨hl, hu⟩ := abs_le.mp he
  constructor
  · linarith [Real.log_le_sub_one_of_pos ht]
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at h
    have h' : (1 : ℝ) - 1 / 10 ^ 22 ≤ T⁻¹ := by linarith
    rw [← one_div, le_div_iff₀ ht] at h'
    linarith

theorem finite_to_enclosure {V J T : ℝ} (hv : V ∈ realInterval) (hj : J ∈ adjustedInterval)
    (ht : 0 < T) (he : |Real.log T| ≤ 1 / (10 : ℝ) ^ 22) :
    coefficient V (J * T) ∈ claimedInterval := by
  obtain ⟨v₁, v₂⟩ := hv
  obtain ⟨j₁, j₂⟩ := hj
  obtain ⟨t₁, t₂⟩ := tail_range ht he
  have jp : 0 ≤ J := le_trans (by norm_num) j₁
  have h₁ := mul_le_mul j₁ t₁ (by norm_num) jp
  have h₂ := mul_le_mul j₂ t₂ ht.le (by norm_num)
  have vp : 0 ≤ V := le_trans (by norm_num) v₁
  have hlo := mul_le_mul v₁ h₁ (by norm_num) vp
  have hhi := mul_le_mul v₂ h₂ (mul_nonneg jp ht.le) (by norm_num)
  unfold claimedInterval coefficient
  exact ⟨by linarith, by linarith⟩

end BeyondBox.SymmetricCover
