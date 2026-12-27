module

public import BeyondBox.CubicFourier.Translate
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The four geometric slopes and their private odd discriminant factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Icosahedron Polynomial

variable {k K : Type*} [Field k] [Field K]

structure Slopes (k : Type*) [Field k] where
  γ : Fin 4 → k
  inj : Function.Injective γ
  A : ∀ x : k, A₀ x = (x - γ 0) * (x - γ 1)
  B : ∀ x : k, B₀ x = (x - γ 2) * (x - γ 3)
  A' : ∀ x : k[X], A₀ x = (x - C (γ 0)) * (x - C (γ 1))
  B' : ∀ x : k[X], B₀ x = (x - C (γ 2)) * (x - C (γ 3))

theorem Slopes.branch (s : Slopes k) (j : Fin 4) : A₀ (s.γ j) * B₀ (s.γ j) = 0 := by
  rw [s.A, s.B]
  fin_cases j <;> simp

theorem has_slopes [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    (h5 : (5 : k) ≠ 0) : Nonempty (Slopes k) := by
  have ex (c : k) : ∃ x, x ^ 2 + 15 * x + c = 0 := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (C 1 * X ^ 2 + C 15 * X + C c)
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    exact ⟨x, by simpa [IsRoot] using hx⟩
  obtain ⟨a,ha⟩ := ex 25
  obtain ⟨b,hb⟩ := ex 57
  have h01 : a ≠ -15 - a := by
    intro e
    apply pow_ne_zero 3 h5
    linear_combination (2 * a + 15) * e - 4 * ha
  have h23 : b ≠ -15 - b := by
    intro e
    apply h3
    linear_combination 4 * hb - (2 * b + 15) * e
  have h02 : a ≠ b := by
    intro e
    apply pow_ne_zero 5 h2
    linear_combination hb - ha + (a + b + 15) * e
  have h03 : a ≠ -15 - b := by
    intro e
    apply pow_ne_zero 5 h2
    linear_combination hb - ha + (a - b) * e
  have h12 : -15 - a ≠ b := by
    intro e
    exact h03 (by linear_combination -e)
  have h13 : -15 - a ≠ -15 - b := by
    intro e
    exact h02 (by linear_combination -e)
  refine ⟨⟨![a,-15 - a,b,-15 - b],?_,?_,?_,?_,?_⟩⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (h01 he).elim
      | exact (h01 he.symm).elim
      | exact (h02 he).elim
      | exact (h02 he.symm).elim
      | exact (h03 he).elim
      | exact (h03 he.symm).elim
      | exact (h12 he).elim
      | exact (h12 he.symm).elim
      | exact (h13 he).elim
      | exact (h13 he.symm).elim
      | exact (h23 he).elim
      | exact (h23 he.symm).elim
  · intro x
    change x ^ 2 + 15 * x + 25 = (x - a) * (x - (-15 - a))
    linear_combination ha
  · intro x
    change x ^ 2 + 15 * x + 57 = (x - b) * (x - (-15 - b))
    linear_combination hb
  · intro x
    change x ^ 2 + 15 * x + 25 = (x - C a) * (x - C (-15 - a))
    have e := congrArg (C : k →+* k[X]) ha
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at e
    rw [map_sub, map_neg, map_ofNat]
    linear_combination e
  · intro x
    change x ^ 2 + 15 * x + 57 = (x - C b) * (x - C (-15 - b))
    have e := congrArg (C : k →+* k[X]) hb
    simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at e
    rw [map_sub, map_neg, map_ofNat]
    linear_combination e

def orderAt : Fin 4 → ℕ := ![5,5,3,3]

def scaled (d c : k) := C d⁻¹ * (X : k[X]) + C (c / d)

def disc (d c : k) : k[X] := C (2 ^ 12 / 27 ^ 4 : k) * A₀ (scaled d c) ^ 5 * B₀ (scaled d c) ^ 3

def scalar (d : k) := (2 ^ 12 / 27 ^ 4 : k) * (d⁻¹) ^ 16

theorem scalar_ne (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {d : k} (hd : d ≠ 0) :
    scalar d ≠ 0 := by
  have h27 : (27 : k) ≠ 0 := by rw [show (27 : k) = 3 ^ 3 by ring]; exact pow_ne_zero _ h3
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h27))
    (pow_ne_zero _ (inv_ne_zero hd))

private theorem regroup {R : Type*} [CommRing R] (a b c d e f : R) :
    a * ((b*c) * (b*d))^5 * ((b*e) * (b*f))^3 =
    a * b^16 * (c^5 * d^5 * e^3 * f^3) := by ring

theorem disc_factors (s : Slopes k) {d : k} (hd : d ≠ 0) (c : k) :
    disc d c = C (scalar d) * ∏ j, (X - C (s.γ j * d - c)) ^ orderAt j := by
  have h (z : k) : scaled d c - C z = C d⁻¹ * (X - C (z * d - c)) := by
    have he : c / d - z = -(d⁻¹ * (z * d - c)) := by field_simp; ring
    unfold scaled
    rw [add_sub_assoc, ← map_sub, he, map_neg, map_mul C d⁻¹, mul_sub]
    simp only [sub_eq_add_neg]
  rw [disc, s.A', s.B', h, h, h, h, Fin.prod_univ_four, scalar, map_mul, map_pow]
  exact regroup _ _ _ _ _ _

end BeyondBox.CubicFourier
