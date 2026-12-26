module

public import BeyondBox.Arc.Periods

/-!
# Large row discrepancy forces a primitive short vector
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

variable {α u l : ℝ}

theorem approximate (α : ℝ) {R : ℝ} (hr : 1 ≤ R) :
    ∃ r : ℚ, r.den ≤ R ∧ |α*r.den-r.num| ≤ 1/R := by
  have hh : 0 < ⌊R⌋₊ := Nat.le_floor (by push_cast; exact hr)
  obtain ⟨r,h,hd⟩ := exists_rat_abs_sub_le_and_den_le α hh
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  refine ⟨r,(Nat.cast_le.mpr hd).trans (Nat.floor_le (by linarith)),?_⟩
  rw [show α*r.den-r.num = (α-(r:ℝ))*r.den by rw [Rat.cast_def]; field_simp,
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right h hp.le).trans (by
    rw [div_mul_eq_div_div,div_mul_cancel₀ _ hp.ne']
    exact one_div_le_one_div_of_le (by linarith) (Nat.lt_floor_add_one R).le)

theorem short {E : ℝ} {X : ℕ} (he : 1 ≤ E) (h₀ : 0 < l) (h₁ : l ≤ 1)
    (hb : 7*E < |count α u l X - X*l|) :
    ∃ r : ℚ, r.den ≤ (X:ℝ)/E ∧ |α*r.den-r.num| ≤ l/E := by
  have hp : 0 < E := zero_lt_one.trans_le he
  obtain ⟨r,hd,ha⟩ := approximate α (show 1 ≤ E/l from (one_le_div h₀).mpr (h₁.trans he))
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hc : close α r := ha.trans (by
    rw [one_div]; exact (inv_le_inv₀ (by positivity) hr).mpr hd)
  have hx := discrepancy hc h₀.le h₁ u X
  rw [one_div,inv_div] at ha
  refine ⟨r,?_,ha⟩
  have hn : E ≤ X/r.den := by linarith [(le_div_iff₀ h₀).mp hd]
  rw [le_div_iff₀ hp,mul_comm]
  exact (le_div_iff₀ hr).mp hn

end Arc

end BeyondBox.Pairs
