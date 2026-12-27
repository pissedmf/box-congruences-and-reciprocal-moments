module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Explicit gradient identities for a separable cubic and the branch at infinity
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistKummer.Quartic

variable (a b : ℚ) (p q : ℚ[X])

def form := q * (p^3 + C a * p * q^2 + C b * q^3)

def gradX := 3 * p^2 * q + C a * q^3

def gradY := p^3 + 3 * C a * p * q^2 + 4 * C b * q^3

def disc := 48 * (4*a^3 + 27*b^2)

def quad (u v w : ℚ) := C u * p^2 + C v * p * q + C w * q^2

theorem quad_bound {m : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m)
    (u v w : ℚ) : (quad p q u v w).natDegree ≤ 2*m := by
  unfold quad
  refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hp)
  · rw [mul_assoc]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le_of_le hp hq).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le 2 hq)

theorem form_bound {m : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
    (form a b p q).natDegree ≤ 4*m := by
  have h₁ := natDegree_pow_le_of_le 3 hp
  have h₂ : (C a*p*q^2).natDegree ≤ 3*m :=
    (natDegree_mul_le_of_le ((natDegree_C_mul_le _ _).trans hp)
      (natDegree_pow_le_of_le 2 hq)).trans (by omega)
  have h₃ := (natDegree_C_mul_le b _).trans (natDegree_pow_le_of_le 3 hq)
  exact (natDegree_mul_le_of_le hq
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h₁ h₂) h₃)).trans (by omega)

/-- Explicit quadratic cofactors for both fifth powers. This controls
finite common zeros of the partial derivatives and degree loss at infinity. -/
theorem bezout {m : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m)
    (r : ℚ[X]) (hr : r = p ∨ r = q) :
    ∃ u v : ℚ[X], u.natDegree ≤ 2*m ∧ v.natDegree ≤ 2*m ∧
      C (disc a b) * r^5 = u * gradX a p q + v * gradY a b p q := by
  rcases hr with rfl | rfl
  · refine ⟨_, _, quad_bound _ _ hp hq (-12*a^2*b) (-1440*a*b^2-216*a^4)
      (-288*a^3*b-1728*b^3), quad_bound _ _ hp hq (disc a b) (36*a^2*b)
      (432*a*b^2+72*a^4), ?_⟩
    simp only [quad, gradX, gradY, disc, map_mul, map_add, map_sub, map_neg, map_pow,
      map_ofNat]
    ring
  · refine ⟨_, _, quad_bound _ _ hp hq (72*a) (-108*b) (192*a^2),
      quad_bound _ _ hp hq 0 (-216*a) (324*b), ?_⟩
    simp only [quad, gradX, gradY, disc, map_mul, map_add, map_neg, map_zero, map_pow,
      map_ofNat]
    ring

def wr := derivative p * q - p * derivative q

theorem wr_ne (hc : IsCoprime p q) (hm : 0 < max p.natDegree q.natDegree) :
    wr p q ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp (show derivative p * q - p * derivative q = 0 from h)
  have hp : derivative p = 0 :=
    dvd_derivative_iff.mp (hc.dvd_of_dvd_mul_right (by
      rw [he]
      exact dvd_mul_right _ _))
  have hq : derivative q = 0 :=
    dvd_derivative_iff.mp (hc.symm.dvd_of_dvd_mul_left (by
      rw [← he]
      exact dvd_mul_left _ _))
  rw [eq_C_of_derivative_eq_zero hp, eq_C_of_derivative_eq_zero hq] at hm
  simp at hm

def bracket (r F : ℚ[X]) := r * derivative F - 4 * derivative r * F

theorem first_wr : gradX a p q * wr p q = bracket q (form a b p q) := by
  unfold gradX wr bracket form
  simp only [derivative_mul, derivative_pow, derivative_C, map_add]
  norm_num
  simp only [map_ofNat]
  ring

theorem second_wr : gradY a b p q * wr p q = -bracket p (form a b p q) := by
  unfold gradY wr bracket form
  simp only [derivative_mul, derivative_pow, derivative_C, map_add]
  norm_num
  simp only [map_ofNat]
  ring

theorem relation {m : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m)
    (r : ℚ[X]) (hr : r = p ∨ r = q) :
    ∃ u v : ℚ[X], u.natDegree ≤ 2*m ∧ v.natDegree ≤ 2*m ∧
      C (disc a b) * (r^5 * wr p q) =
        u * bracket q (form a b p q) - v * bracket p (form a b p q) := by
  obtain ⟨u, v, hu, hv, he⟩ := bezout a b p q hp hq r hr
  refine ⟨u, v, hu, hv, ?_⟩
  rw [← mul_assoc, he, add_mul, mul_assoc, mul_assoc v, first_wr, second_wr, mul_neg, sub_eq_add_neg]

end BeyondBox.TwistKummer.Quartic
