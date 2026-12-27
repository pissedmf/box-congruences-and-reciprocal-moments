module

public import BeyondBox.StructuredEnergy.Box

/-!
# Canonical generators for a radial majorant
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {p H : ℕ} {τ : ZMod p}

/-- Rotate a nonzero lattice point to the unique half-open quadrant. -/
private theorem rotate (hτ : τ ^ 2 = -1) {a b : ℤ} (hx : a ≠ 0 ∨ b ≠ 0)
    (ha : -(H:ℤ) ≤ a ∧ a ≤ (H:ℤ)) (hb : -(H:ℤ) ≤ b ∧ b ≤ (H:ℤ)) :
    ∃ z ∈ quarter H ×ˢ range 4, liftValue τ z = reduce τ (a,b) ∧
      sizeSq z.1 = a ^ 2 + b ^ 2 := by
  have hcases : (0 < a ∧ 0 ≤ b) ∨ (0 < b ∧ a ≤ 0) ∨
      (a < 0 ∧ b ≤ 0) ∨ (b < 0 ∧ 0 ≤ a) := by omega
  rcases hcases with h | h | h | h
  · refine ⟨((a,b),0), ?_, by simp [liftValue], rfl⟩
    simp only [quarter,mem_product,mem_Icc,mem_range]
    omega
  · refine ⟨((b,-a),1), ?_, ?_, by simp [sizeSq,add_comm]⟩
    · simp only [quarter,mem_product,mem_Icc,mem_range]
      omega
    · simp only [liftValue, reduce, pow_one, Int.cast_neg]
      rw [mul_add, ← mul_assoc, ← sq, hτ]
      ring
  · refine ⟨((-a,-b),2), ?_, ?_, by simp [sizeSq]⟩
    · simp only [quarter,mem_product,mem_Icc,mem_range]
      omega
    · simp only [liftValue, reduce, hτ, Int.cast_neg]
      ring
  · refine ⟨((-b,a),3), ?_, ?_, by simp [sizeSq,add_comm]⟩
    · simp only [quarter,mem_product,mem_Icc,mem_range]
      omega
    · simp only [liftValue, reduce, Int.cast_neg]
      rw [pow_succ, hτ, mul_add, ← mul_assoc, mul_assoc (-1:ZMod p) τ τ, ← sq, hτ]
      ring

theorem difference_lift [Fact p.Prime] (hτ : τ ^ 2 = -1) {u : ZMod p}
    (hu : u ∈ diff (progression τ H)) :
    ∃ z ∈ quarter H ×ˢ range 4, liftValue τ z = u ∧ sizeSq z.1 ≤ 2 * (H:ℤ) ^ 2 := by
  obtain ⟨hu₀,hu⟩ := mem_erase.mp hu
  obtain ⟨x,hx,y,hy,hxy⟩ := mem_sub.mp hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  let a := z.1 - w.1
  let b := z.2 - w.2
  have he : reduce τ (a,b) = u := (reduce_diff z w).trans hxy
  have hx : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    apply hu₀
    rw [← he, h.1, h.2]
    simp [reduce]
  simp only [box, mem_product, mem_Icc] at hz hw
  have ha : -(H:ℤ) ≤ a ∧ a ≤ (H:ℤ) := by unfold a; omega
  have hb : -(H:ℤ) ≤ b ∧ b ≤ (H:ℤ) := by unfold b; omega
  obtain ⟨t,ht,h₁,h₂⟩ := rotate hτ hx ha hb
  refine ⟨t,ht,h₁.trans he,?_⟩
  rw [h₂]
  nlinarith [mul_nonneg (show 0 ≤ H + a by omega) (show 0 ≤ (H:ℤ) - a by omega),
    mul_nonneg (show 0 ≤ H + b by omega) (show 0 ≤ (H:ℤ) - b by omega)]

end BeyondBox.StructuredEnergy
