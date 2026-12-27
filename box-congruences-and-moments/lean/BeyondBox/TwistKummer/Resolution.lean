module

public import BoxMoments.Geometry.Height
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

/-!
# Generic separation from rational truncated Vojta
-/

@[expose] public section

noncomputable section

open Filter Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistKummer

variable {S : Type*} {pairs : Datum → Prop} {height : S → ℝ} {δ : S → S → ℝ}

/-- Inputs on a fixed model principalizing the diagonal. The logarithmic
height named canonical in Datum is the height of K plus the reduced boundary.
The field canonical below represents K alone. Local heights refer to the real
place. All constants in these comparisons belong to the fixed model. -/
structure Resolution (pairs : Datum → Prop) (height : S → ℝ) (δ : S → S → ℝ) where
  Y : Datum
  allowed : pairs Y
  left : Y.Point → S
  right : Y.Point → S
  canonical : Y.Point → ℝ
  reduced : Y.Point → ℝ
  diagonal : Y.Point → ℝ
  m : ℝ
  A : ℝ
  D : ℝ
  multiplicity : 0 < m
  degree : 0 < A
  /-- Fixed canonical class perturbed by an arbitrarily small ample class.
  This is the BDPP and Kodaira-lemma input for non-uniruled models. -/
  lower : ∀ η : ℚ, 0 < η → ∃ C : ℝ, ∀ᶠ y in Y.generic,
    -(η : ℝ) * Y.ample y - C ≤ canonical y
  inverse : ∀ᶠ y in Y.generic,
    Y.ample y ≤ A * (height (left y) + height (right y)) + D
  local_height : ∀ᶠ y in Y.generic,
    -log (δ (left y) (right y)) ≤ diagonal y + D
  divisor : ∀ᶠ y in Y.generic, diagonal y ≤ m * reduced y + D
  decomposition : ∀ᶠ y in Y.generic,
    reduced y ≤ Y.canonical y - canonical y - Y.count y + D

/-- Shrinking the rational Vojta parameter compensates for both the
multiplicity of the diagonal and the degree of the rational inverse. -/
theorem Resolution.generic_separation (R : Resolution pairs height δ) (hv : Truncated pairs)
    (hh : ∀ p, 0 ≤ height p) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ C : ℝ, ∀ᶠ y in R.Y.generic,
      -log (δ (R.left y) (R.right y)) ≤
        ρ * (height (R.left y) + height (R.right y)) + C := by
  have hm := R.multiplicity
  have ha := R.degree
  obtain ⟨η, hη, hu⟩ := exists_rat_btwn
    (show 0 < ρ / (2 * R.m * R.A) by positivity)
  have he : 0 < η := by exact_mod_cast hη
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 2 * R.m * R.A)).mp hu
  obtain ⟨B, hb⟩ := hv _ R.allowed η he
  obtain ⟨E, hk⟩ := R.lower η he
  refine ⟨R.m * (2 * (η : ℝ) * R.D + B + E + R.D) + 2 * R.D, ?_⟩
  filter_upwards [hb, hk, R.inverse, R.local_height, R.divisor, R.decomposition]
    with y hV hK hI hL hD hd
  have hred : R.reduced y ≤ 2 * (η:ℝ) * R.Y.ample y + B + E + R.D := by
    linarith only [hV, hK, hd]
  have hred' := mul_le_mul_of_nonneg_left hred hm.le
  have hI' := mul_le_mul_of_nonneg_left hI
    (show 0 ≤ 2 * R.m * (η:ℝ) by positivity)
  have hsmall' := mul_le_mul_of_nonneg_right hsmall.le
    (add_nonneg (hh (R.left y)) (hh (R.right y)))
  linarith only [hred', hI', hsmall', hD, hL]

end BeyondBox.TwistKummer
