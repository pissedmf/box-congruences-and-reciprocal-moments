module

public import BeyondBox.Icosahedron.Quintic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Explicit descent of the quintic and degree-nine form
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*}

section Integral

variable [CommRing K]

theorem f_involution (u v x : K) :
    f (-15 - u) (-180 - v) (3 - x) = -f u v x := by
  unfold f
  ring

theorem F_involution (u v : K) : F (-15 - u) (-180 - v) = -F u v := by
  unfold F F₀ F₁ F₂
  ring

/-- Sixteen times d² times the descended monic polynomial. -/
def twistNumerator (d u v x : K) : K :=
  16*d^2*x^5 + 16*d^2*u*x^4 + 200*d*x^3 + (16*d*v - 216*d*u)*x^2 +
    (625 - 16*d*u^2)*x + 16*d*u^3 - 2223*u + 108*v

/-- The scalar chosen to clear the branch denominators is four. -/
def twistBranch (d u v : K) : K :=
  64*d^3*u^7 - 21104*d^2*u^5 + 1328*d^2*u^4*v - 16*d^2*u^3*v^2 +
    1691628*d*u^3 - 206264*d*u^2*v + 8244*d*u*v^2 - 108*d*v^3 + 96875*u - 3125*v

def twistR (d D U V : K) : K :=
  64*d^3*U^7*D^2 - 21104*d^2*U^5*D^4 + 1328*d^2*U^4*V*D^2 - 16*d^2*U^3*V^2 +
    1691628*d*U^3*D^6 - 206264*d*U^2*V*D^4 + 8244*d*U*V^2*D^2 - 108*d*V^3 +
    96875*U*D^8 - 3125*V*D^6

theorem twistR_weight (d t D U V : K) :
    twistR d (t * D) (t * U) (t ^ 3 * V) = t ^ 9 * twistR d D U V := by
  unfold twistR
  ring

theorem twistR_one (d U V : K) : twistR d 1 U V = twistBranch d U V := by
  simp [twistR, twistBranch]

end Integral

section Field

variable [Field K] [CharZero K]

def twistPoly (d u v : K) : K[X] :=
  C ((16 * d ^ 2)⁻¹) * twistNumerator (C d) (C u) (C v) X

theorem f_descent (α u v x : K) :
    16 * f (-15 / 2 + α * u) (-90 + α * v) (3 / 2 + α * x) =
      α * twistNumerator (α ^ 2) u v x := by
  unfold f twistNumerator
  ring

theorem F_descent (α u v : K) :
    4 * F (-15 / 2 + α * u) (-90 + α * v) = α * twistBranch (α ^ 2) u v := by
  unfold F F₀ F₁ F₂ twistBranch
  ring

theorem eval_twistPoly (α u v x : K) (hα : α ≠ 0) :
    (twistPoly (α ^ 2) u v).eval x =
      (α⁻¹) ^ 5 * f (-15 / 2 + α * u) (-90 + α * v) (3 / 2 + α * x) := by
  have e : (twistPoly (α ^ 2) u v).eval x =
      (16 * (α ^ 2) ^ 2)⁻¹ * twistNumerator (α ^ 2) u v x := by
    simp [twistPoly, twistNumerator]
  have hf := f_descent α u v x
  rw [e]
  generalize f (-15 / 2 + α * u) (-90 + α * v) (3 / 2 + α * x) = z at hf ⊢
  field_simp
  linear_combination -hf

omit [CharZero K] in
theorem twistR_eq (d D U V : K) (hD : D ≠ 0) :
    twistR d D U V = D ^ 9 * twistBranch d (U / D) (V / D ^ 3) := by
  rw [← twistR_one, ← twistR_weight, mul_one, mul_div_cancel₀ U hD,
    mul_div_cancel₀ V (pow_ne_zero _ hD)]

theorem twistR_descent (α D U V : K) :
    4 * R D (-15 / 2 * D + α * U) (-90 * D ^ 3 + α * V) =
      α * twistR (α ^ 2) D U V := by
  by_cases hD : D = 0
  · subst D
    simp [twistR]
    ring
  rw [R_eq _ _ _ hD, twistR_eq _ _ _ _ hD]
  rw [add_div, add_div, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ (pow_ne_zero 3 hD),
    mul_div_assoc, mul_div_assoc]
  rw [mul_left_comm, F_descent, mul_left_comm]

end Field

end BeyondBox.Icosahedron
