module

public import Mathlib.Analysis.MeanInequalities

/-!
# A linear majorant for fractional conditional weights
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] {δ : ℝ}

/-- The chord between first and half powers of an atom. -/
def tilt (δ x : ℝ) := x + 2 * δ * (√x - x)

/-- A substitute for the fractional-power weight that is linear in the tilt. -/
theorem tilt_majorizes (hδ : 0 < δ) (hd : δ ≤ 1 / 2) {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 - δ) ≤ tilt δ x := by
  rcases hx.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by linarith : 1 - δ ≠ 0)]
    simp [tilt]
  have ha := Real.geom_mean_le_arith_mean2_weighted
    (by linarith : 0 ≤ 1 - 2 * δ) (by linarith : 0 ≤ 2 * δ) h.le (sqrt_nonneg x) (by ring)
  rw [sqrt_eq_rpow, ← Real.rpow_mul h.le, ← Real.rpow_add h,
    show 1 - 2 * δ + 1 / 2 * (2 * δ) = 1 - δ by ring] at ha
  unfold tilt
  rw [sqrt_eq_rpow]
  linarith

/-- Total excess of the half powers over the atoms. -/
def excess (q : D → ℝ) := ∑ d, (√(q d) - q d)

theorem tilt_sum (q : D → ℝ) (ht : ∑ d, q d = 1) :
    (∑ d, tilt δ (q d)) = 1 + 2 * δ * excess q := by
  simp only [tilt, sum_add_distrib, ht, excess, mul_sum]

theorem atom_le_one {q : D → ℝ} (hq : ∀ d, 0 ≤ q d) (ht : ∑ d, q d = 1)
    (d : D) : q d ≤ 1 :=
  (single_le_sum (f := q) (fun i _ => hq i) (mem_univ d)).trans ht.le

theorem le_tilt {q : D → ℝ} (hq : ∀ d, 0 ≤ q d) (ht : ∑ d, q d = 1)
    (hδ : 0 ≤ δ) (d : D) : q d ≤ tilt δ (q d) := by
  unfold tilt
  have hd := atom_le_one hq ht d
  have hl : q d ≤ √(q d) := by
    nlinarith [sq_sqrt (hq d), sqrt_nonneg (q d), mul_le_of_le_one_right (hq d) hd]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hl))

theorem excess_le {q : D → ℝ} (hq : ∀ d, 0 ≤ q d) (ht : ∑ d, q d = 1) :
    excess q ≤ Fintype.card D := by
  have h (d : D) : √(q d) - q d ≤ 1 := by
    have := sqrt_le_sqrt (atom_le_one hq ht d)
    rw [sqrt_one] at this
    linarith [hq d]
  simpa [excess] using sum_le_sum (s := univ) (fun d _ => h d)

/-- If the half powers have a substantial excess, the normalized tilted law
has a quantitative complement to every atom. -/
theorem excess_loss [Nonempty D] {q : D → ℝ} (hq : ∀ d, 0 ≤ q d) (ht : ∑ d, q d = 1)
    (hδ : 0 ≤ δ) (hd : 2 * δ * Fintype.card D ≤ 1) (κ : ℝ) (d : D) :
    κ * (excess q - κ * Fintype.card D) / Fintype.card D ≤
      1 - tilt δ (q d) / (∑ e, tilt δ (q e)) := by
  have hM : 0 < (Fintype.card D : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := D))
  have hx (e : D) : (√(q e) - q e)^2 ≤ 1 - q d := by
    have ha : (√(q e) - q e)^2 ≤ q e * (1 - q e) := by
      have hs := sqrt_le_sqrt (atom_le_one hq ht e)
      rw [sqrt_one] at hs
      have hb : q e ≤ √(q e) := by nlinarith [sq_sqrt (hq e), sqrt_nonneg (q e)]
      nlinarith [sq_sqrt (hq e), mul_le_mul_of_nonneg_left hb (hq e)]
    refine ha.trans ?_
    by_cases he : d = e
    · rw [he]
      nlinarith [sq_nonneg (1 - q e)]
    have hqed : q e + q d ≤ 1 := by
      have hi := sum_le_sum_of_subset_of_nonneg (subset_univ ({e,d} : Finset D)) (fun i _ _ => hq i)
      simpa [Ne.symm he, ht] using hi
    nlinarith [sq_nonneg (q e)]
  have hy (e : D) : 2 * κ * (√(q e) - q e) ≤ κ^2 + (1 - q d) := by
    nlinarith [hx e, sq_nonneg (κ - (√(q e) - q e))]
  have hsum := sum_le_sum (s := univ) (fun e _ => hy e)
  rw [← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  have hl : κ * (excess q - κ * Fintype.card D) / Fintype.card D ≤ (1 - q d) / 2 := by
    rw [div_le_iff₀ hM]
    unfold excess
    nlinarith [mul_nonneg hM.le (sq_nonneg κ)]
  have hlift (e : D) := le_tilt hq ht hδ e
  have ht₀ := sum_le_sum (s := univ) (fun e _ => hlift e)
  rw [ht] at ht₀
  have ht₂ : (∑ e, tilt δ (q e)) ≤ 2 := by
    rw [tilt_sum _ ht]
    linarith [mul_le_mul_of_nonneg_left (excess_le hq ht) (show 0 ≤ 2 * δ by positivity)]
  have hc := sum_le_sum (s := univ.erase d) (fun e _ => hlift e)
  have heq (f : D → ℝ) : (∑ e ∈ univ.erase d, f e) = (∑ e, f e) - f d :=
    eq_sub_of_add_eq' (add_sum_erase univ f (mem_univ d))
  rw [heq, heq, ht] at hc
  refine hl.trans ?_
  have hpos : 0 < (∑ e, tilt δ (q e)) := by linarith
  rw [one_sub_div hpos.ne', le_div_iff₀ hpos]
  linarith [mul_le_mul_of_nonneg_left ht₂ (sub_nonneg.mpr (atom_le_one hq ht d))]

end BeyondBox.DigitMatrix
