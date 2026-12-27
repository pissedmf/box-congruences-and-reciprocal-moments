module

public import BeyondBox.FieldParameters.Region

/-!
# From the usual volume tail to squared cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters.Region



/-- The zero multiplicity can approach m. The weaker exponent used in
the comparison is still available uniformly for each fixed cover. -/
theorem decay_exponent {a m B : ℝ} (ha : 0 < a) (ham : a ≤ m) (hb : 2*m < B) :
    γ (2*m/B) ≤ (B/a - 2)/2 := by
  have hm : 0 < m := ha.trans_le ham
  have hp : 0 < B := by linarith
  have h : 2 - 2*m/B ≤ B/(2*m) := by
    field_simp
    nlinarith [sq_nonneg (B-2*m)]
  have hl := div_le_div_of_nonneg_left hp.le (by positivity : 0 < 2*a)
    (mul_le_mul_of_nonneg_left ham (by norm_num : (0:ℝ) ≤ 2))
  have ht : 2*m/B < 1 := (div_lt_one hp).mpr hb
  rw [show B / (2*a) = (B/a)/2 by ring] at hl
  unfold γ
  linarith

/-- Translate the usual radius tail into the squared-cutoff convention. -/
def of_volume {a m B V C : ℝ} (ha : 0 < a) (ham : a ≤ m) (hb : 2*m < B)
    (hv : 0 < V) (hc : V ≤ C) (vol : ℝ → ℝ)
    (hvol : ∀ L, 0 < L → 0 ≤ vol L ∧ vol L ≤ V ∧ vol L ≤ 4 * L ^ 2)
    (ht : ∀ L, 1 ≤ L → V - vol L ≤ C * L ^ (2 - B / a)) : Region (2*m/B) where
  V := V
  C := C
  a := (B/a - 2)/2
  cap := fun y ↦ vol (Real.sqrt y)
  Vpos := hv
  Vle := hc
  decay := decay_exponent ha ham hb
  nonneg := fun _ h ↦ (hvol _ (Real.sqrt_pos.mpr h)).1
  bounded := fun _ h ↦ (hvol _ (Real.sqrt_pos.mpr h)).2.1
  box := fun y h ↦ (hvol _ (Real.sqrt_pos.mpr h)).2.2.trans_eq (by rw [Real.sq_sqrt h.le])
  cusp := by
    intro y hy
    have hp := zero_le_one.trans hy
    have hs : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
    refine (ht _ hs).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp, one_div y, Real.inv_rpow hp, ← Real.rpow_neg hp]
    congr 2
    ring

end BeyondBox.FieldParameters.Region
