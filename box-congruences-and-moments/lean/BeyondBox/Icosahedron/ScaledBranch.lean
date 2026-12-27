module

public import BeyondBox.Icosahedron.Residual
public import BeyondBox.SquareAlgebra.Denominator
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integral identities for the generator y = Dx
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


open SquareAlgebra

variable {A B : Type*}

section Ring

variable [CommRing A] [CommRing B]

def Qh (D x : A) : A := x^2 - 3*x*D + 9*D^2

def Eh (D U x : A) : A :=
  3*x^3 + (5*U + 24*D)*x^2 + (U^2 - 16*D^2)*x - U^3 -
    24*U^2*D - 144*U*D^2 - 192*D^3

def scaledFirst (D U V x : A) : A :=
  5*x^4 + 4*U*x^3 - (18*U*D + 30*D^2)*x^2 + 2*V*x -
    U^2*D^2 + 12*U*D^3 + 25*D^4 - 3*V*D

def scaledSecond (D U V x : A) : A :=
  10*x^3 + 6*U*x^2 - (18*U*D + 30*D^2)*x + V

theorem map_Qh (π : A →+* B) (D x : A) :
    π (Qh D x) = Qh (π D) (π x) := by
  simp [Qh, map_ofNat]

theorem map_Eh (π : A →+* B) (D U x : A) :
    π (Eh D U x) = Eh (π D) (π U) (π x) := by
  simp [Eh, map_ofNat]

theorem map_scaledFirst (π : A →+* B) (D U V x : A) :
    π (scaledFirst D U V x) = scaledFirst (π D) (π U) (π V) (π x) := by
  simp [scaledFirst, map_ofNat]

theorem map_scaledSecond (π : A →+* B) (D U V x : A) :
    π (scaledSecond D U V x) = scaledSecond (π D) (π U) (π V) (π x) := by
  simp [scaledSecond, map_ofNat]

theorem map_scaled_value (π : A →+* B) (D U V x : A) :
    π (scaled D U V x) = scaled (π D) (π U) (π V) (π x) := by
  simp [scaled, map_ofNat]

theorem map_R_value (π : A →+* B) (D U V : A) :
    π (R D U V) = R (π D) (π U) (π V) := by
  simp [R, map_ofNat]

theorem map_J_value (π : A →+* B) (D U : A) :
    π (J D U) = J (π D) (π U) := by
  simp [J, map_ofNat]

end Ring

section Field

variable [Field A]

theorem Qh_eq (D x : A) (hD : D ≠ 0) : Qh D x = D^2 * Q (x/D) := by
  unfold Qh Q
  field_simp

theorem Eh_eq (D U x : A) (hD : D ≠ 0) :
    Eh D U x = D^3 * residual (U/D) (x/D) := by
  unfold Eh residual
  field_simp

theorem scaledFirst_eq (D U V x : A) (hD : D ≠ 0) :
    scaledFirst D U V x = D^4 * first (U/D) (V/D^3) (x/D) := by
  unfold scaledFirst first
  field_simp

theorem scaledSecond_eq (D U V x : A) (hD : D ≠ 0) :
    scaledSecond D U V x = D^3 * second (U/D) (V/D^3) (x/D) := by
  unfold scaledSecond second
  field_simp

theorem scaled_root_branch (D U V x : A) (hD : D ≠ 0) (hQ : Qh D x ≠ 0)
    (hx : scaled D U V x = 0) :
    Qh D x * R D U V = scaledFirst D U V x ^ 2 * Eh D U x := by
  rw [Qh_eq _ _ hD] at hQ
  rw [scaled_eq _ _ _ _ hD] at hx
  have h := root_branch _ _ _ (mul_ne_zero_iff.mp hQ).2
    ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 5 hD))
  rw [Qh_eq _ _ hD, R_eq _ _ _ hD, scaledFirst_eq _ _ _ _ hD, Eh_eq _ _ _ hD]
  linear_combination D^11 * h

theorem double_units (D U V x : A) (h2 : (2 : A) ≠ 0) (hD : D ≠ 0)
    (hJ : J D U ≠ 0) (hx : scaled D U V x = 0)
    (hfirst : first (U/D) (V/D^3) (x/D) = 0) :
    Qh D x ≠ 0 ∧ Eh D U x ≠ 0 ∧ scaledSecond D U V x ≠ 0 := by
  rw [J_eq _ _ hD] at hJ
  rw [scaled_eq _ _ _ _ hD] at hx
  have hAB := (mul_ne_zero_iff.mp hJ).2
  have h₀ := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 5 hD)
  have hQ := no_pole _ _ _ (mul_ne_zero_iff.mp hAB).2 h₀
  obtain ⟨hs, hr⟩ := second_residual_ne_zero _ _ _ h2 hAB h₀ hfirst
  rw [Qh_eq _ _ hD, Eh_eq _ _ _ hD, scaledSecond_eq _ _ _ _ hD]
  exact ⟨mul_ne_zero (pow_ne_zero _ hD) hQ, mul_ne_zero (pow_ne_zero _ hD) hr,
    mul_ne_zero (pow_ne_zero _ hD) hs⟩

end Field

theorem integral_root_branch [CommRing A] [IsDomain A] (D U V x : A)
    (hD : D ≠ 0) (hQ : Qh D x ≠ 0) (hx : scaled D U V x = 0) :
    Qh D x * R D U V = scaledFirst D U V x ^ 2 * Eh D U x := by
  let j := algebraMap A (FractionRing A)
  have hj : Function.Injective j := IsFractionRing.injective _ _
  apply hj
  rw [map_mul, map_Qh, map_R_value, map_mul, map_pow, map_scaledFirst, map_Eh]
  apply scaled_root_branch
  · exact fun e => hD (hj (e.trans (map_zero j).symm))
  · rw [← map_Qh]
    exact fun e => hQ (hj (e.trans (map_zero j).symm))
  · rw [← map_scaled_value, hx, map_zero]

end BeyondBox.Icosahedron
