module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import BeyondBox.Icosahedron.Quintic

/-!
# The branch cubic has no polynomial root over a field of characteristic above three
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Icosahedron Polynomial

variable {k : Type*} [Field k]

/-- Any polynomial root has degree at most three, by the unique dominant cubic term. -/
theorem degree_bound (h3 : (3 : k) ≠ 0) {v : k[X]} (h : F X v = 0) : v.natDegree ≤ 3 := by
  by_contra! hn
  have h₀ : (F₀ (X : k[X])).natDegree ≤ 7 := by unfold F₀; compute_degree!
  have h₁ : (F₁ (X : k[X])).natDegree ≤ 4 := by unfold F₁; compute_degree!
  have h₂ : (F₂ (X : k[X])).natDegree ≤ 3 := by unfold F₂; compute_degree!
  have hv : v ≠ 0 := by intro e; simp [e] at hn
  have hc : (27 : k[X]) ≠ 0 := by
    rw [show (27 : k[X]) = C (3 : k) ^ 3 by rw [map_ofNat]; ring]
    exact pow_ne_zero _ (C_ne_zero.mpr h3)
  have h₁' := natDegree_mul_le (p := F₁ (X : k[X])) (q := v)
  have h₂' := natDegree_mul_le (p := F₂ (X : k[X])) (q := v ^ 2)
  rw [natDegree_pow] at h₂'
  have h₃ := natDegree_add_le (F₀ (X : k[X])) (F₁ X * v)
  have h₄ := natDegree_add_le (F₀ X + F₁ X * v) (F₂ X * v ^ 2)
  unfold F at h
  rw [sub_eq_zero] at h
  rw [h, natDegree_mul hc (pow_ne_zero _ hv), natDegree_pow] at h₄
  omega

def r9 (a : k) := -27 * a ^ 3 - 4 * a ^ 2
def r8 (a b : k) := -81 * a ^ 2 * b - 90 * a ^ 2 - 8 * a * b
def r7 (a b c : k) := -81 * a ^ 2 * c + 1386 * a ^ 2 - 81 * a * b ^ 2 - 180 * a * b -
  8 * a * c + 332 * a - 4 * b ^ 2 + 16
def r6 (a b c d : k) := -81 * a ^ 2 * d + 6480 * a ^ 2 - 162 * a * b * c + 2772 * a * b -
  180 * a * c - 8 * a * d + 9240 * a - 27 * b ^ 3 - 90 * b ^ 2 - 8 * b * c + 332 * b + 840
def r5 (a b c d : k) := -162 * a * b * d + 12960 * a * b - 81 * a * c ^ 2 + 2772 * a * c -
  180 * a * d + 44284 * a - 81 * b ^ 2 * c + 1386 * b ^ 2 - 180 * b * c - 8 * b * d +
  9240 * b - 4 * c ^ 2 + 332 * c + 13624
def r4 (a b c d : k) := -162 * a * c * d + 12960 * a * c + 2772 * a * d + 36240 * a -
  81 * b ^ 2 * d + 6480 * b ^ 2 - 81 * b * c ^ 2 + 2772 * b * c - 180 * b * d +
  44284 * b - 90 * c ^ 2 - 8 * c * d + 9240 * c + 332 * d + 68280

set_option maxHeartbeats 1100000 in
theorem infinity_expansion (a b c d : k) :
    F X (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) =
      C (r9 a) * X ^ 9 + C (r8 a b) * X ^ 8 + C (r7 a b c) * X ^ 7 +
      C (r6 a b c d) * X ^ 6 + C (r5 a b c d) * X ^ 5 + C (r4 a b c d) * X ^ 4 +
      C (-81*a*d^2 + 12960*a*d - 28400*a - 162*b*c*d + 12960*b*c + 2772*b*d +
        36240*b - 27*c^3 + 1386*c^2 - 180*c*d + 44284*c - 4*d^2 + 9240*d + 91032) * X ^ 3 +
      C (-81*b*d^2 + 12960*b*d - 28400*b - 81*c^2*d + 6480*c^2 + 2772*c*d + 36240*c -
        90*d^2 + 44284*d - 54720) * X ^ 2 +
      C (-81*c*d^2 + 12960*c*d - 28400*c + 1386*d^2 + 36240*d - 109600) * X ^ 1 +
      C (-27*d^3 + 6480*d^2 - 28400*d + 24000) * X ^ 0 := by
  simp only [F, F₀, F₁, F₂, r9, r8, r7, r6, r5, r4, map_add, map_mul, map_sub,
    map_neg, map_pow, map_ofNat]
  ring

set_option maxHeartbeats 600000 in
theorem no_coefficients (h2 : (2 : k) ≠ 0) (a b c d : k) (h9 : r9 a = 0)
    (h8 : r8 a b = 0) (h7 : r7 a b c = 0) (h6 : r6 a b c d = 0)
    (h5 : r5 a b c d = 0) (h4 : r4 a b c d = 0) : False := by
  unfold r9 at h9
  unfold r8 at h8
  unfold r7 at h7
  unfold r6 at h6
  unfold r5 at h5
  unfold r4 at h4
  have mul16 (x : k) (hx : 2 ^ 4 * x = 0) := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ h2)
  by_cases ha : a = 0
  · subst a
    have hb : 2 ^ 2 * ((b - 2) * (b + 2)) = 0 := by linear_combination -h7
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left (pow_ne_zero _ h2)) with h|h
    · have hb := sub_eq_zero.mp h
      subst b
      have hc : c = 58 := sub_eq_zero.mp (mul16 _ (by linear_combination -h6))
      subst c
      have hd : d = 236 := sub_eq_zero.mp (mul16 _ (by linear_combination -h5))
      subst d
      apply pow_ne_zero 6 h2
      linear_combination -h4
    · have hb := eq_neg_of_add_eq_zero_left h
      subst b
      have hc : c = -2 := sub_eq_zero.mp (mul16 _ (by linear_combination h6))
      subst c
      have hd : d = 4 := sub_eq_zero.mp (mul16 _ (by linear_combination h5))
      subst d
      apply pow_ne_zero 6 h2
      linear_combination h4
  · have ha' : 27 * a + 4 = 0 := by
      apply (mul_eq_zero.mp (show a ^ 2 * (27 * a + 4) = 0 by linear_combination -h9)).resolve_left
      exact pow_ne_zero _ ha
    have hb : 3 * b + 10 = 0 := by
      apply mul16
      linear_combination (-243*a*b - 270*a + 12*b + 40) * ha' - 81 * h8
    have hc : 3 * c + 14 = 0 := by
      apply mul16
      linear_combination (-243*a*c + 4158*a - 243*b^2 - 540*b + 12*c + 380) * ha' +
        216 * b * hb - 81 * h7
    have hd : d = 0 := by
      apply mul16
      linear_combination (-81*a*d + 6480*a - 162*b*c + 2772*b - 180*c + 4*d + 8280) * ha' +
        (-243*b^2 + 144*c - 708) * hb - 240 * hc - 27 * h6
    apply pow_ne_zero 7 h2
    linear_combination 27 * h5 - (-162*b*d + 12960*b - 81*c^2 + 2772*c - 180*d + 44284) * ha' -
      (-729*b*c + 12474*b + 810*c + 144*d + 24300) * hb - (72*c - 3744) * hc + 720 * hd

set_option maxHeartbeats 900000 in
theorem no_polynomial_root (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (v : k[X]) :
    F X v ≠ 0 := by
  intro h
  have hv := v.as_sum_range_C_mul_X_pow' (n := 4) (Nat.lt_succ_of_le (degree_bound h3 h))
  have hv' : v = C (v.coeff 3) * X ^ 3 + C (v.coeff 2) * X ^ 2 + C (v.coeff 1) * X +
      C (v.coeff 0) := by
    simpa only [sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one, zero_add,
      add_comm, add_left_comm, add_assoc] using hv
  rw [hv', infinity_expansion] at h
  apply no_coefficients h2 (v.coeff 3) (v.coeff 2) (v.coeff 1) (v.coeff 0)
  · have hc := congrArg (fun f : k[X] => f.coeff 9) h
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_zero, zero_add, add_zero] at hc
    simpa using hc
  · have hc := congrArg (fun f : k[X] => f.coeff 8) h
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_zero, zero_add, add_zero] at hc
    simpa using hc
  · have hc := congrArg (fun f : k[X] => f.coeff 7) h
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_zero, zero_add, add_zero] at hc
    simpa using hc
  · have hc := congrArg (fun f : k[X] => f.coeff 6) h
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_zero, zero_add, add_zero] at hc
    simpa using hc
  · have hc := congrArg (fun f : k[X] => f.coeff 5) h
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_zero, zero_add, add_zero] at hc
    simpa using hc
  · have hc := congrArg (fun f : k[X] => f.coeff 4) h
    norm_num only [coeff_add, coeff_C_mul_X_pow, coeff_zero, zero_add, add_zero] at hc
    simpa using hc

end BeyondBox.CubicFourier
