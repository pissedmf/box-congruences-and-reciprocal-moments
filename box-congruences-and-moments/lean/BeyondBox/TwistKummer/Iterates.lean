module

public import BeyondBox.TwistKummer.Geometric
public import BeyondBox.TwistKummer.Duplication

/-!
# Iterating the projective x-coordinate of an actual group point
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

namespace BeyondBox.TwistKummer.Geometric


variable {A B d : ℤ} {x y : ℚ} {P : (curve A B).Point} {z : Fin 2 → ℚ}

/-- A pair of rationals represents a projective x-coordinate over the
algebraic closure. This also covers the point at infinity. -/
def Rep (P : (curve A B).Point) (z : Fin 2 → ℚ) : Prop :=
  ∃ s : K, s ≠ 0 ∧ ∀ i, (z i : K) = s * P.xRep i

theorem Rep.ne_zero (hr : Rep P z) : z ≠ 0 := by
  intro hz
  obtain ⟨s, hs, h⟩ := hr
  apply P.xRep_ne_zero
  ext i
  have hh := (h i).symm
  rw [hz, Pi.zero_apply, Rat.cast_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hs

theorem Rep.step (hr : Rep P z) : Rep (P + P) (Duplication.double A B z) := by
  obtain ⟨s, hs, h⟩ := hr
  obtain ⟨t, ht, hh⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P P
  rw [sub_self, Point.sym2x_eq, Point.sym2x_eq, Point.xRep_zero] at hh
  have hx := congrFun hh 0
  have hy := congrFun hh 1
  simp [addSubMap, curve, b₂, b₄, b₆, b₈] at hx hy
  refine ⟨s^4*t, mul_ne_zero (pow_ne_zero _ hs) ht, ?_⟩
  intro i
  fin_cases i
  · simp [Duplication.double, h]
    rw [mul_assoc _ t]
    refine Eq.trans ?_ (congrArg (fun z : K ↦ s^4 * z) hx.symm)
    ring!
  · simp [Duplication.double, h]
    rw [mul_assoc _ t]
    refine Eq.trans ?_ (congrArg (fun z : K ↦ s^4 * z) hy.symm)
    ring!

/-- The n-th quartic iterate computes the x-coordinate of [2^n]P on
the fixed curve. This statement includes specializations that hit infinity. -/
theorem iterate (h : 4*A^3 + 27*B^2 ≠ 0) (he : (d:ℚ)*y^2 = cubic A B x) (n : ℕ) :
    Rep ((2^n:ℕ) • point h d x y) ((Duplication.double A B)^[n] ![x, 1]) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul, Function.iterate_zero_apply, point_eq h he]
    refine ⟨1, one_ne_zero, ?_⟩
    intro i
    fin_cases i <;> simp
  | succ n ih =>
    rw [pow_succ', mul_smul, two_smul, Function.iterate_succ_apply']
    exact ih.step

end BeyondBox.TwistKummer.Geometric
