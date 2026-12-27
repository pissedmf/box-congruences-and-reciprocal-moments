module

public import BeyondBox.TwistKummer.Jacobian
public import BeyondBox.TwistKummer.Heights
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Actual group values on the fixed geometric elliptic curve
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace BeyondBox.TwistKummer.Geometric

abbrev K := AlgebraicClosure ℚ

def curve (A B : ℤ) : Affine K := ⟨0, 0, 0, A, B⟩

variable {A B d : ℤ} {x y : ℚ}

def root (d : ℤ) : K :=
  (IsAlgClosed.exists_pow_nat_eq (d:K) (by decide : 0 < 2)).choose

theorem root_sq (d : ℤ) : root d ^ 2 = (d:K) :=
  (IsAlgClosed.exists_pow_nat_eq (d:K) (by decide : 0 < 2)).choose_spec

theorem discriminant (h : 4*A^3 + 27*B^2 ≠ 0) : (curve A B).Δ ≠ 0 := by
  have he : (curve A B).Δ = -16 * (4*(A:K)^3 + 27*(B:K)^2) := by
    simp only [Δ, curve, b₂, b₄, b₆, b₈]
    ring
  rw [he]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

/-- The change of coordinates used on every twist preserves x and
lands in the nonsingular affine locus of the fixed curve. -/
theorem on_curve (h : 4*A^3 + 27*B^2 ≠ 0) (he : (d:ℚ)*y^2 = cubic A B x) :
    (curve A B).Nonsingular (x:K) (root d * y) := by
  apply ((curve A B).equation_iff_nonsingular_of_Δ_ne_zero (discriminant h)).mp
  rw [equation_iff, mul_pow, root_sq]
  have hm := congrArg (fun q : ℚ ↦ (q:K)) he
  simp only [cubic, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_add] at hm
  simpa only [curve, zero_mul, zero_add, add_zero] using hm

/-- The default value away from the twist equation is never used for
tuples. It makes the evaluation function total. -/
def point (h : 4*A^3 + 27*B^2 ≠ 0) (d : ℤ) (x y : ℚ) : (curve A B).Point :=
  if he : (d:ℚ)*y^2 = cubic A B x then .some _ _ (on_curve h he) else 0

theorem point_eq (h : 4*A^3 + 27*B^2 ≠ 0) (he : (d:ℚ)*y^2 = cubic A B x) :
    point h d x y = Point.some _ _ (on_curve h he) := dite_eq_left he

theorem point_neg (h : 4*A^3 + 27*B^2 ≠ 0) (d : ℤ) (x y : ℚ) :
    point h d x (-y) = -point h d x y := by
  by_cases he : (d:ℚ)*y^2 = cubic A B x
  · have he' : (d:ℚ)*(-y)^2 = cubic A B x := by rwa [neg_sq]
    rw [point_eq h he', point_eq h he, Point.neg_some, Point.some.injEq]
    simp [negY, curve]
  · have he' : (d:ℚ)*(-y)^2 ≠ cubic A B x := by rwa [neg_sq]
    simp only [point, dite_eq_right he, dite_eq_right he', neg_zero]

def evaluate (h : 4*A^3 + 27*B^2 ≠ 0) : Evaluation (curve A B).Point where
  point := point h
  negate := point_neg h

theorem evaluation_eq (h : 4*A^3 + 27*B^2 ≠ 0) {I : Type*}
    (P : Points (cubic A B) I) (i : Option I) :
    (evaluate h).point P.d (P.x i) (P.y i) =
      Point.some _ _ (on_curve h (P.on_twist i)) := point_eq h (P.on_twist i)

end BeyondBox.TwistKummer.Geometric
