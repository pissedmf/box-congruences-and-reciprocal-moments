module

public import BeyondBox.DivisorTransfer.Mass

/-!
# Moving two sides costs at most four boundary strips
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

variable {f : ZMod q → ℝ}

omit [NeZero q] in
theorem Variation.move (h : Variation f B) (x y : ZMod q) (X Y i : ℕ) :
    |rect f x y X Y - rect f (x+i) y X Y| ≤ 2*B*(1+(i:ℝ)*Y/q) := by
  have he : rect f x y X Y + rect f (x+X) y i Y =
      rect f x y i Y + rect f (x+i) y X Y := by
    rw [← rect_add,← rect_add, Nat.add_comm]
  rw [show rect f x y X Y - rect f (x+i) y X Y =
    rect f x y i Y - rect f (x+X) y i Y by linarith only [he]]
  have h₁ := h.bound x y i Y
  have h₂ := h.bound (x+X) y i Y
  exact (abs_sub _ _).trans (by linarith only [h₁,h₂])

omit [NeZero q] in
theorem Variation.translate (h : Variation f B) (hb : 0 ≤ B)
    (x y : ZMod q) (hi : (i:ℝ) ≤ ρ*X) (hj : (j:ℝ) ≤ ρ*Y) :
    |rect f x y X Y| ≤ |rect f (x+i) (y+j) X Y| + 4*B*(1+ρ*((X:ℝ)*Y/q)) := by
  have each (I U V : ℕ) (hi' : (I:ℝ) ≤ ρ*U) :
      2*B*(1+(I:ℝ)*V/q) ≤ 2*B*(1+ρ*((U:ℝ)*V/q)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← mul_div_assoc,← mul_assoc]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi' (by positivity)) (by positivity))
  have hx := (abs_sub_abs_le_abs_sub _ _).trans
    ((h.move x y X Y i).trans (each i X Y hi))
  have hy := (abs_sub_abs_le_abs_sub _ _).trans
    ((h.move y (x+i) Y X j).trans (each j Y X hj))
  rw [rect_swap f y, rect_swap f (y+j), mul_comm (Y:ℝ) (X:ℝ)] at hy
  linarith only [hx,hy]

end BeyondBox.DivisorTransfer
