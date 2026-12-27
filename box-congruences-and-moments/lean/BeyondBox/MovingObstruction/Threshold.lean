module

public import BeyondBox.MovingObstruction.Arithmetic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# The transition exponent for an irrational coefficient
-/

@[expose] public section

noncomputable section

open Filter Real BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.MovingObstruction

variable {α t : ℝ}

/-- Dirichlet approximation and escape of reduced denominators give μ ≥ 2. -/
theorem liouvilleWith_two (hα : Irrational α) : LiouvilleWith 2 α := by
  refine ⟨1, frequently_atTop.mpr ?_⟩
  intro D
  obtain ⟨n, he, hn⟩ := ((tendsto_natCast_atTop_atTop.eventually (Limit.escape hα D)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨r, hr, hd⟩ := exists_rat_abs_sub_le_and_den_le α hn
  have hp : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hd' : (r.den : ℝ) ≤ n := by exact_mod_cast hd
  have hl : |α - r| * r.den ≤ 1 / ((n : ℝ) + 1) := by
    rw [← le_div_iff₀ hp, ← div_mul_eq_div_div]
    exact hr
  refine ⟨r.den, he r ?_, r.num, ?_, ?_⟩
  · rw [← abs_of_pos hp, ← abs_mul, Rat.cast_def, sub_mul, div_mul_cancel₀ _ hp.ne'] at hl
    exact hl.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  · rw [← Rat.cast_def]
    exact hα.ne_rat _
  rw [← Rat.cast_def, rpow_two, sq]
  exact hr.trans_lt (one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_right (by linarith) hp))

theorem two_le_exponent (hα : Irrational α) : ((2 : ℝ) : EReal) ≤ Limit.exponent α :=
  Limit.le_exponent (liouvilleWith_two hα)

/-- The threshold is zero for infinite irrationality exponent. -/
def criticalScale (α : ℝ) : ℝ :=
  if Limit.exponent α = ⊤ then 0 else 2 / ((Limit.exponent α).toReal - 1)

theorem exponent_real (hα : Irrational α) (h : Limit.exponent α ≠ ⊤) :
    ((Limit.exponent α).toReal : EReal) = Limit.exponent α :=
  EReal.coe_toReal h (ne_of_gt ((EReal.bot_lt_coe _).trans_le (two_le_exponent hα)))

theorem two_le_exponent_real (hα : Irrational α) (h : Limit.exponent α ≠ ⊤) :
    2 ≤ (Limit.exponent α).toReal := by
  refine EReal.coe_le_coe_iff.mp ?_
  rw [exponent_real hα h]
  exact two_le_exponent hα

theorem exponent_real_gt_one (hα : Irrational α) (h : Limit.exponent α ≠ ⊤) :
    1 < (Limit.exponent α).toReal :=
  (by norm_num : (1 : ℝ) < 2).trans_le (two_le_exponent_real hα h)

theorem criticalScale_nonneg (hα : Irrational α) : 0 ≤ criticalScale α := by
  unfold criticalScale
  split
  · exact le_rfl
  · next h => exact (div_pos (by norm_num) (sub_pos.mpr (exponent_real_gt_one hα h))).le

theorem criticalScale_lt_iff (hα : Irrational α) (ht : 0 < t) :
    criticalScale α < t ↔ ((1 + 2 / t : ℝ) : EReal) < Limit.exponent α := by
  unfold criticalScale
  split
  · next h => rw [h]; exact iff_of_true ht (EReal.coe_lt_top _)
  · next h =>
    rw [← exponent_real hα h, EReal.toReal_coe, EReal.coe_lt_coe_iff, div_lt_iff₀
      (sub_pos.mpr (exponent_real_gt_one hα h)), add_comm (1 : ℝ), ← lt_sub_iff_add_lt,
      div_lt_iff₀ ht, mul_comm]

theorem criticalScale_le_iff (hα : Irrational α) (ht : 0 < t) :
    criticalScale α ≤ t ↔ ((1 + 2 / t : ℝ) : EReal) ≤ Limit.exponent α := by
  unfold criticalScale
  split
  · next h => rw [h]; exact iff_of_true ht.le le_top
  · next h =>
    rw [← exponent_real hα h, EReal.toReal_coe, EReal.coe_le_coe_iff, div_le_iff₀
      (sub_pos.mpr (exponent_real_gt_one hα h)), add_comm (1 : ℝ), ← le_sub_iff_add_le,
      div_le_iff₀ ht, mul_comm]

/-- The two cases in the converse of the centers theorem. -/
def ConverseRange (α t : ℝ) : Prop :=
  criticalScale α < t ∨ (t = criticalScale α ∧ 0 < t ∧ criticalLiminf α t < ⊤)

/-- Exactly the exponents at which the rational grid recurs with bounded error. -/
theorem converseRange_iff (hα : Irrational α) :
    ConverseRange α t ↔ 0 < t ∧ Recurrent α t := by
  constructor
  · rintro (h | ⟨_, ht, hf⟩)
    · have ht := (criticalScale_nonneg hα).trans_lt h
      exact ⟨ht, recurrent_of_exponent ((criticalScale_lt_iff hα ht).mp h)⟩
    exact ⟨ht, recurrent_iff_liminf.mpr hf⟩
  rintro ⟨ht, hf⟩
  have he := Limit.le_exponent ((recurrent_iff_liouvilleWith hα).mp hf)
  rcases ((criticalScale_le_iff hα ht).mpr he).lt_or_eq with h | h
  · exact Or.inl h
  exact Or.inr ⟨h.symm, ht, recurrent_iff_liminf.mp hf⟩

end BeyondBox.MovingObstruction
