module

public import BeyondBox.Mixed.Circle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The zero-level, rank and squarefreeness obstructions
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.ArithmeticChart


variable {p : ℕ} [Fact p.Prime]

theorem two_reciprocals {x y t : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) :
    x⁻¹ + y⁻¹ = t ↔ (x-t⁻¹)*(y-t⁻¹) = (t⁻¹)^2 := by
  have he : (x-t⁻¹)*(y-t⁻¹)-(t⁻¹)^2 = -(x+y-t*x*y)/t := by field_simp; ring
  rw [← sub_eq_zero (a := (x-t⁻¹)*(y-t⁻¹)),he,div_eq_zero_iff,neg_eq_zero,or_iff_left ht]
  field_simp
  constructor <;> intro h <;> linear_combination h

theorem three_reciprocals {x y z t : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x⁻¹ + y⁻¹ + z⁻¹ = t ↔ x*y + y*z + z*x - t*x*y*z = 0 := by
  field_simp
  constructor <;> intro h <;> linear_combination h

/-- In the split case the entire line through the origin is on the zero circle. -/
theorem split_line {u : ZMod p} (h : u^2 = -1) (y : ZMod p) :
    (u*y)^2 + y^2 = 0 := by rw [mul_pow,h,neg_one_mul,neg_add_cancel]

/-- Two equal rows measure just one direction. -/
theorem repeated_rows :
    (univ.image fun x : ZMod p => (x,x)).card = p := by
  rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),card_univ,ZMod.card]

/-- The repeated form x+y cuts out a whole translate of the kernel. -/
theorem missing_rank (A : Finset (ZMod p)) :
    A.card ≤ ((A ×ˢ (A.image fun x => 1-x)).filter fun z => (z.1 + z.2)^2 = 1).card := by
  let f := fun x : ZMod p => (x,1-x)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  rw [← card_image_of_injective A hi]
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_image_of_mem _ hx⟩,?_⟩
  change (x+(1-x))^2 = 1
  ring

/-- Multiplication by x+yT on the basis 1,T of the dual numbers. -/
def dualMatrix (x y : ZMod p) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![x,0;y,x]

theorem dual_mul (x y a b : ZMod p) :
    (dualMatrix x y).mulVec ![a,b] = ![x*a,y*a+x*b] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,dualMatrix]

theorem dual_norm (x y : ZMod p) : (dualMatrix x y).det = x^2 := by
  simp [dualMatrix,Matrix.det_fin_two,pow_two]

/-- At a rectangular input with one very short side the two factors do not
collapse to the volume factor, even for a square modulus scale. -/
theorem unequal_lengths {s : ℝ} (h : 1 < s) :
    max 1 ((s^2*1)/(s^2)) < max 1 (s^2/s) * max 1 (1/s) := by
  have hs : 0 < s := zero_lt_one.trans h
  rw [mul_one,div_self (by positivity),max_self,pow_two,mul_div_cancel_right₀ _ hs.ne',
    max_eq_right h.le,max_eq_left (by simpa using (one_div_le_one_div_of_le zero_lt_one h.le)),
    mul_one]
  exact h

end BeyondBox.ArithmeticChart
