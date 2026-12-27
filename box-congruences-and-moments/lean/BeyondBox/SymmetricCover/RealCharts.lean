module

public import BeyondBox.SymmetricCover.HalfLine
public import BeyondBox.SymmetricCover.EulerIntegral

/-!
# The pointwise change of variables to the three Euler integrands
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover

abbrev cut : ℝ := 31 / 4
abbrev hExp : ℝ := 3 / 7
abbrev kExp : ℝ := 4 / 7

def midMap (u : ℝ) := cut - (cut - 1) * u
def lastMap (u : ℝ) := cut / u

def midScale := (4 : ℝ) ^ (-hExp) * cut ^ (-(1 / 2 : ℝ))

private theorem powers_cancel {x : ℝ} (hx : 0 < x) :
    x * x ^ (-kExp) * x ^ (-hExp) = 1 := by
  rw [mul_assoc, ← Real.rpow_add hx, show -kExp + -hExp = -1 by norm_num [hExp, kExp],
    Real.rpow_neg_one, mul_inv_cancel₀ hx.ne']

private theorem half_cancel {u : ℝ} (hu : 0 < u) :
    (cut / u) ^ (-(1 / 2 : ℝ)) / u =
      cut ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) := by
  rw [Real.div_rpow (by norm_num [cut]) hu.le, div_div, ← Real.rpow_add_one hu.ne',
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, div_eq_mul_inv, Real.rpow_neg hu.le]

theorem first_weight {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    squareWeight u = (31 : ℝ) ^ (-hExp) * eulerWeight (1 / 2) hExp hExp (1 / cut) u := by
  have h₁ : 0 < 1 - (1 / cut) * u := by unfold cut; linarith [hu.2]
  rw [squareWeight, abs_of_neg (sub_neg.mpr hu.2),
    abs_of_neg (by linarith [hu.2] : 4 * u - 31 < 0), neg_sub,
    show -(4 * u - 31) = 31 * (1 - 1 / cut * u) by unfold cut; ring,
    Real.mul_rpow (by norm_num) h₁.le, eulerWeight,
    show hExp - 1 = -kExp by norm_num [hExp, kExp],
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  unfold hExp kExp
  ring

theorem middle_weight {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |-(cut - 1)| * squareWeight (midMap u) =
      midScale * eulerWeight kExp hExp (1 / 2) (1 - 1 / cut) u := by
  have hb : 0 < cut := by norm_num [cut]
  have hr : 0 < cut - 1 := by norm_num [cut]
  have hz : 0 < 1 - (1 - 1 / cut) * u := by unfold cut; linarith [hu.2]
  have h₁ : |midMap u - 1| = (cut - 1) * (1 - u) := by
    rw [show midMap u - 1 = (cut - 1) * (1 - u) by unfold midMap; ring,
      abs_of_pos (mul_pos hr (sub_pos.mpr hu.2))]
  have h₂ : |4 * midMap u - 31| = 4 * ((cut - 1) * u) := by
    rw [show 4 * midMap u - 31 = -(4 * ((cut - 1) * u)) by unfold midMap cut; ring,
      abs_neg, abs_of_pos (mul_pos (by norm_num) (mul_pos hr hu.1))]
  have he : midMap u = cut * (1 - (1 - 1 / cut) * u) := by unfold midMap cut; ring
  rw [abs_neg, abs_of_pos hr, squareWeight, h₁, h₂, he,
    Real.mul_rpow hb.le hz.le, Real.mul_rpow hr.le (sub_pos.mpr hu.2).le,
    Real.mul_rpow (by norm_num) (mul_pos hr hu.1).le, Real.mul_rpow hr.le hu.1.le,
    midScale, eulerWeight, show hExp - 1 = -kExp by norm_num [hExp, kExp],
    show kExp - 1 = -hExp by norm_num [hExp, kExp]]
  calc
    _ = ((cut - 1) * (cut - 1) ^ (-kExp) * (cut - 1) ^ (-hExp)) *
        (4 ^ (-hExp) * cut ^ (-(1 / 2 : ℝ))) *
        (u ^ (-hExp) * (1 - u) ^ (-kExp) * (1 - (1 - 1 / cut) * u) ^ (-(1 / 2 : ℝ))) := by ring
    _ = _ := by rw [powers_cancel hr, one_mul]

theorem last_weight {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    |-(cut / u ^ 2)| * squareWeight (lastMap u) =
      midScale * eulerWeight (1 / 2) kExp kExp (1 / cut) u := by
  have hb : 0 < cut := by norm_num [cut]
  have hx := hu.1
  have hy : 0 < cut / u := div_pos hb hx
  have hz : 0 < 1 - 1 / cut * u := by unfold cut; linarith [hu.2]
  have h₁ : |lastMap u - 1| = cut / u * (1 - 1 / cut * u) := by
    rw [show lastMap u - 1 = cut / u * (1 - 1 / cut * u) by unfold lastMap; field_simp,
      abs_of_pos (mul_pos hy hz)]
  have h₂ : |4 * lastMap u - 31| = 4 * (cut / u * (1 - u)) := by
    rw [show 4 * lastMap u - 31 = 4 * (cut / u * (1 - u)) by
      unfold lastMap cut; field_simp,
      abs_of_pos (mul_pos (by norm_num) (mul_pos hy (sub_pos.mpr hu.2)))]
  rw [abs_neg, abs_of_pos (by positivity : 0 < cut / u ^ 2), squareWeight, h₁, h₂, lastMap,
    Real.mul_rpow hy.le hz.le, Real.mul_rpow (by norm_num) (mul_pos hy (sub_pos.mpr hu.2)).le,
    Real.mul_rpow hy.le (sub_pos.mpr hu.2).le, midScale, eulerWeight,
    show kExp - 1 = -hExp by norm_num [hExp, kExp],
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  calc
    _ = (cut / u * (cut / u) ^ (-kExp) * (cut / u) ^ (-hExp)) *
        ((cut / u) ^ (-(1 / 2 : ℝ)) / u) * 4 ^ (-hExp) *
        (1 - 1 / cut * u) ^ (-kExp) * (1 - u) ^ (-hExp) := by field_simp
    _ = _ := by rw [powers_cancel hy, half_cancel hx]; ring

end BeyondBox.SymmetricCover
