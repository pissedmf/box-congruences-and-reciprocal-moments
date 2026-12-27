module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Power scales and absorption of fixed constants
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real Filter

/-- `L` is the logarithm of the base parameter. -/
def mag (L a : ℝ) := exp (a*L)

variable {L a b : ℝ}

theorem mag_pos (L a : ℝ) : 0 < mag L a := exp_pos _

@[simp] theorem log_mag (L a : ℝ) : log (mag L a) = a*L := log_exp _

@[simp] theorem mag_zero (L : ℝ) : mag L 0 = 1 := by simp [mag]

theorem mag_mul (L a b : ℝ) : mag L a * mag L b = mag L (a+b) := by
  rw [mag,mag,mag,← exp_add,add_mul]

theorem mag_div (L a b : ℝ) : mag L a / mag L b = mag L (a-b) := by
  rw [mag,mag,mag,← exp_sub,sub_mul]

theorem mag_sq (L a : ℝ) : mag L a ^ 2 = mag L (a+a) := by
  rw [sq,mag_mul]

theorem mag_pow (L a : ℝ) (k : ℕ) : mag L a ^ k = mag L (k*a) := by
  rw [mag,mag,← exp_natCast_mul,mul_assoc]

theorem mag_mono (hL : 0 ≤ L) (h : a ≤ b) : mag L a ≤ mag L b :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hL)

theorem mag_lt (hL : 0 < L) (h : a < b) : mag L a < mag L b :=
  exp_lt_exp.mpr (mul_lt_mul_of_pos_right h hL)

theorem mag_one (hL : 0 < L) (ha : 0 < a) : 1 < mag L a :=
  one_lt_exp_iff.mpr (mul_pos ha hL)

theorem mag_grows (ha : 0 < a) : Tendsto (fun L => mag L a) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)

theorem mag_absorb (C : ℝ) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, C * mag L a ≤ mag L b := by
  filter_upwards [(mag_grows (sub_pos.mpr hab)).eventually (eventually_ge_atTop C)]
    with L h
  rw [← le_div_iff₀ (mag_pos L a),mag_div]
  exact h

theorem mag_absorb_linear (C : ℝ) (hab : a < b) :
    ∀ᶠ L : ℝ in atTop, C * L * mag L a ≤ mag L b := by
  let t := (b-a)/2
  have ht : 0 < t := by unfold t; linarith
  filter_upwards [(mag_grows ht).eventually (eventually_ge_atTop (C/t)),
    eventually_ge_atTop (0:ℝ)] with L h hL
  rw [← le_div_iff₀ (mag_pos L a),mag_div,show b-a=t+t by unfold t; ring,← mag_mul]
  have hu : t*L ≤ mag L t := by unfold mag; linarith [add_one_le_exp (t*L)]
  have he := mul_le_mul h hu (mul_nonneg ht.le hL) (mag_pos L t).le
  exact (show C*L = (C/t) * (t*L) by field_simp).trans_le he

end BeyondBox.SparseSieve
