module

public import BeyondBox.Tail.Products

/-!
# Upper and lower scales forced by a nonempty group
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

structure Range (C X δ : ℝ) (r : ℚ) : Prop where
  big : 1 ≤ C
  size : 4*C^3 ≤ X
  pos : 0 < δ
  small : δ ≤ 1/2
  window : Window X δ r

variable (g : Range C X δ r)
include g

theorem Range.cp : 0 < C := by linarith [g.big]

theorem Range.cx : C^2 ≤ X := by
  have hh := g.big
  nlinarith only [g.size,mul_le_mul_of_nonneg_left hh (sq_nonneg C),sq_nonneg C]

theorem Range.below : C ≤ X := by nlinarith [g.big,g.cx]

theorem Range.base : 1 ≤ X := g.big.trans g.below

theorem Range.xp : 0 < X := g.cp.trans_le g.below

theorem Range.arc (hd : 1 ≤ D) : 0 < gap C X D ∧ 4*gap C X D ≤ 1 := by
  have hp := g.cp
  have hx := g.xp
  have hp' := zero_lt_one.trans_le hd
  unfold gap
  rw [← mul_div_assoc,(div_le_one (by positivity))]
  exact ⟨by positivity,le_trans (le_trans
    (mul_le_mul_of_nonneg_left (show C ≤ C^3 by simpa using pow_le_pow_right₀ g.big (show 1 ≤ 3 by decide)) (by norm_num : (0:ℝ)≤4)) g.size)
    (le_mul_of_one_le_right hx.le hd)⟩

theorem Range.force (h : A*B ≤ top C X D) (hd : 1 ≤ D)
    {v : Point} (hv : In (r:ℝ) A B (gap C X D) v) :
    D ≤ C^2 * exp ((1-δ)*log X) := by
  have hx := g.xp
  have hc := g.cp
  have hp := zero_lt_one.trans_le hd
  have hq : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have ht := shape hv h
  by_cases he : grid r v.mul v.z = 0
  · have hz : (r.den:ℤ) ∣ r.num * v.mul := ⟨v.z,sub_eq_zero.mp he⟩
    have hw : r.den ∣ v.mul := by exact_mod_cast (reduced r).symm.dvd_of_dvd_mul_left hz
    have hb := (Nat.cast_le.mpr (Nat.le_of_dvd ht.1 hw)).trans ht.2
    rw [top,le_div_iff₀ hp,mul_comm (r.den:ℝ)] at hb
    refine ((le_div_iff₀ hq).mpr hb).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (g.window.first hx) (sq_nonneg _)
  have hb : (1:ℝ) ≤ |((grid r v.mul v.z:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs he
  rw [show ((grid r v.mul v.z:ℤ):ℝ) = r.den * Point.residual (r:ℝ) v by
    unfold grid Point.residual; rw [Rat.cast_def]; push_cast; field_simp,
    abs_mul,abs_of_pos hq] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_left hv.error hq.le)
  rw [gap,← mul_div_assoc,one_le_div (by positivity)] at hh
  refine le_trans (b := C*((r.den:ℝ)/X)) ?_
    (mul_le_mul (by nlinarith [g.big] : C ≤ C^2) (g.window.second hx) (by positivity)
      (sq_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ hx,mul_comm D,mul_comm C]
  exact hh

end Tail

end BeyondBox.Pairs
