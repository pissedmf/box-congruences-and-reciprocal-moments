module

public import BeyondBox.SquareAlgebra.Residues
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.FieldSimp

/-!
# The two simple reductions at primes of the denominator
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron Polynomial

variable {K : Type*} [CommRing K]

/-- The integral equation for y = Dx. -/
def scaled (d u v y : K) : K :=
  y^5 + u*y^4 - (6*u*d + 10*d^2)*y^3 + v*y^2 +
    (-u^2*d^2 + 12*u*d^3 + 25*d^4 - 3*v*d)*y +
    u^3*d^2 + 24*u^2*d^3 + 27*u*d^4 - 24*d^5 + 9*v*d^2

/-- The integral equation on the unscaled x chart. -/
def affine (d u v x : K) : K :=
  d^3*x^5 + u*d^2*x^4 - (6*u*d^2 + 10*d^3)*x^3 + v*x^2 +
    (-u^2*d + 12*u*d^2 + 25*d^3 - 3*v)*x +
    u^3 + 24*u^2*d + 27*u*d^2 - 24*d^3 + 9*v

theorem scaled_eq {L : Type*} [Field L] (d u v y : L) (hd : d ≠ 0) :
    scaled d u v y = d^5 * f (u/d) (v/d^3) (y/d) := by
  unfold scaled f
  field_simp

theorem affine_eq {L : Type*} [Field L] (d u v x : L) (hd : d ≠ 0) :
    affine d u v x = d^3 * f (u/d) (v/d^3) x := by
  unfold affine f
  field_simp

theorem scaled_zero (u v y : K) : scaled 0 u v y = y^2 * (y^3 + u*y^2 + v) := by
  unfold scaled
  ring

theorem affine_zero (u v x : K) : affine 0 u v x = v * Q x + u ^ 3 := by
  unfold affine Q
  ring

def leadingCubic (u v : K) : K[X] := X^3 + C u*X^2 + C v

def leadingQuad (u v : K) : K[X] := C v * QPoly + C u ^ 3

def denDelta (u v : K) := v * (4*u^3 + 27*v)

theorem cubic_certificate (u v : K) :
    (4*C u^3 + 6*C u^2*X + 27*C v) * leadingCubic u v +
      (-2*C u^3*X - 2*C u^2*X^2 - 3*C u*C v - 9*C v*X) * derivative (leadingCubic u v) =
    C (denDelta u v) := by
  simp [leadingCubic, derivative_mul, denDelta, map_ofNat]
  ring

theorem quad_certificate (u v : K) :
    4*C v * leadingQuad u v + (-2*C v*X + 3*C v) * derivative (leadingQuad u v) =
    C (denDelta u v) := by
  simp [leadingQuad, QPoly, Q, derivative_mul, derivative_pow, denDelta, map_ofNat]
  ring

structure DenominatorSimple (u v : K) : Prop where
  unit_v : v ≠ 0
  unit_disc : denDelta u v ≠ 0
  cubic : (leadingCubic u v).Separable
  quad : (leadingQuad u v).Separable

private theorem cert_simple {L : Type*} [Field L] {p a b : L[X]} {δ : L}
    (hδ : δ ≠ 0) (h : a * p + b * derivative p = C δ) : p.Separable := by
  refine ⟨C δ⁻¹ * a, C δ⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_mul, inv_mul_cancel₀ hδ, map_one]

theorem denominator_simple {L : Type*} [Field L] {u v : L} (h : R 0 u v ≠ 0) :
    DenominatorSimple u v := by
  rw [R_zero] at h
  have hv : v ≠ 0 := by intro he; simp [he] at h
  have hd : denDelta u v ≠ 0 := mul_ne_zero hv (mul_ne_zero_iff.mp h).2
  exact ⟨hv, hd, cert_simple hd (cubic_certificate u v), cert_simple hd (quad_certificate u v)⟩

theorem denominator_simple_mod {d u v : ℤ} {p : ℕ} [Fact p.Prime]
    (hd : (p : ℤ) ∣ d) (hr : ¬ (p : ℤ) ∣ R d u v) : DenominatorSimple (u : ZMod p) v := by
  have h := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (R d u v) p).mp hr
  rw [cast_R, (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr hd] at h
  exact denominator_simple h

end BeyondBox.SquareAlgebra
