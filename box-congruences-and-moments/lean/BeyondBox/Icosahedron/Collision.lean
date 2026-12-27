module

public import BeyondBox.Icosahedron.ScaledBranch

/-!
# A pair of colliding roots and the normalized derivative
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


open SquareAlgebra

variable {A k : Type*} [CommRing A] [Field k]

def slope (D U V x y : A) : A :=
  x^4 + x^3*y + x^2*y^2 + x*y^3 + y^4 + U*(x^3+x^2*y+x*y^2+y^3) -
    (6*U*D+10*D^2)*(x^2+x*y+y^2) + V*(x+y) -
    U^2*D^2 + 12*U*D^3 + 25*D^4 - 3*V*D

def quotientAt (D U V x y : A) : A :=
  4*x^3 + 3*x^2*y + 2*x*y^2 + y^3 + U*(3*x^2+2*x*y+y^2) -
    (6*U*D+10*D^2)*(2*x+y) + V

theorem slope_identity (D U V x y : A) :
    scaled D U V x - scaled D U V y = (x-y) * slope D U V x y := by
  unfold scaled slope
  ring

theorem slope_derivative (D U V x y : A) :
    scaledFirst D U V x = (x-y)*quotientAt D U V x y + slope D U V x y := by
  unfold scaledFirst quotientAt slope
  ring

theorem map_quotientAt (π : A →+* k) {x y : A} (h : π y = π x) (D U V : A) :
    π (quotientAt D U V x y) = scaledSecond (π D) (π U) (π V) (π x) := by
  simp [quotientAt, scaledSecond, map_ofNat, h]
  ring

theorem pair_derivative [IsDomain A] {D U V x y : A}
    (hx : scaled D U V x = 0) (hy : scaled D U V y = 0) (hxy : x ≠ y) :
    scaledFirst D U V x = (x-y) * quotientAt D U V x y := by
  have h := slope_identity D U V x y
  rw [hx, hy, sub_zero] at h
  rw [slope_derivative D U V x y, (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr hxy),
    add_zero]

theorem collision_first [IsDomain A] (π : A →+* k) {D U V x y : A}
    (hx : scaled D U V x = 0) (hy : scaled D U V y = 0) (hxy : x ≠ y)
    (he : π y = π x) : π (scaledFirst D U V x) = 0 := by
  rw [pair_derivative hx hy hxy, map_mul, map_sub, he, sub_self, zero_mul]

variable [IsDomain A] [IsIntegrallyClosed A]

/-- At a double root the derivative times the residual cubic, divided by
a square factor of R, has integral, nonzero reduction. -/
theorem normalized_root (π : A →+* k) {D U V t e x : A}
    (ht : t ≠ 0) (he : π e ≠ 0) (hR : R D U V = t ^ 2 * e)
    (h2 : (2 : k) ≠ 0) (hD : π D ≠ 0) (hJ : π (J D U) ≠ 0)
    (hx : scaled D U V x = 0)
    (hfirst : first (π U / π D) (π V / π D ^ 3) (π x / π D) = 0) :
    ∃ z : A, scaledFirst D U V x * Eh D U x = t * z ∧ π z ≠ 0 := by
  have hD' : D ≠ 0 := fun h => hD (by rw [h, map_zero])
  have hx' := congrArg π hx
  rw [map_scaled_value, map_zero] at hx'
  rw [map_J_value] at hJ
  obtain ⟨hQ, hE, _⟩ := double_units _ _ _ _ h2 hD hJ hx' hfirst
  rw [← map_Qh] at hQ
  rw [← map_Eh] at hE
  have hQ' : Qh D x ≠ 0 := fun h => hQ (by rw [h, map_zero])
  have h := integral_root_branch D U V x hD' hQ' hx
  rw [hR] at h
  have hh : (scaledFirst D U V x * Eh D U x)^2 = t^2 * (e * Qh D x * Eh D U x) := by
    linear_combination -(Eh D U x) * h
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show t^2 ∣ (scaledFirst D U V x * Eh D U x)^2 from ⟨_, hh⟩)
  refine ⟨z, hz, fun hzero => ?_⟩
  rw [hz, mul_pow] at hh
  have e' := congrArg π (mul_left_cancel₀ (pow_ne_zero 2 ht) hh)
  rw [map_pow, hzero, zero_pow (by decide : 2 ≠ 0), map_mul, map_mul] at e'
  exact mul_ne_zero (mul_ne_zero he hQ) hE e'.symm

end BeyondBox.Icosahedron
