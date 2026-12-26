module

public import BeyondBox.Tail.Order

/-!
# Three costs of the prime-transfer estimate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

variable {y : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hx : 0 < X) (hy : 1 ≤ y)
include ha hb hc hx hy

theorem area (h : A*B ≤ top C X (y^8)) :
    y^8*y*((28+24*(100*y^6))*A*B*gap C X (y^8)) ≤ 2428*C^3*X := by
  have hp := zero_lt_one.trans_le hy
  have he : 28+24*(100*y^6) ≤ 2428*y^6 := by linarith [one_le_pow₀ (n:=6) hy]
  rw [mul_assoc _ A B]
  refine le_trans (b := y^8*y*(2428*y^6 * top C X (y^8) * gap C X (y^8))) ?_ ?_
  · unfold gap
    gcongr
  unfold top gap
  field_simp
  simpa using hy

omit ha hb in
theorem boundary (h : A+B ≤ 2*C*X*(y^8)^2) :
    y^8*y*(12*(A+B)*exp (-(32*y))) ≤ 24*C*X := by
  have hp := zero_lt_one.trans_le hy
  refine le_trans (b := y^8*y*(12*(2*C*X*(y^8)^2)*(1/(y^8)^4))) ?_ ?_
  · have := damping hy
    gcongr
  field_simp
  linarith [one_le_pow₀ (n:=7) hy]

theorem shorter (h : A*B ≤ top C X (y^8)) : min A B ≤ C*X/y^4 := by
  have hp := zero_lt_one.trans_le hy
  have h' := mul_le_mul (min_le_left A B) (min_le_right A B) (le_min ha.le hb.le) ha.le
  have hi : min A B * min A B ≤ (C*X/y^4)^2 := h'.trans (h.trans_eq (by
    unfold top; field_simp))
  nlinarith [show 0 < C*X/y^4 by positivity]

theorem sieved (h : A*B ≤ top C X (y^8)) :
    y^8*y*(min A B*(2*exp 2*(32*y)/(100*y^6))) ≤ exp 2 * C * X := by
  have hp := zero_lt_one.trans_le hy
  have he := shorter ha hb hc hx hy h
  refine le_trans (b := y^8*y*(C*X/y^4*(2*exp 2*(32*y)/(100*y^6)))) (by gcongr) ?_
  field_simp
  norm_num

end Tail

end BeyondBox.Pairs
