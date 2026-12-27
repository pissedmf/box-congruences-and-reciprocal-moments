module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Tactic.ComputeDegree

/-!
# Certificates for consecutive polynomial pseudo-remainders
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*} [CommRing K]

namespace Certificate

def vec1 (a b : K) : K[X] :=
  C a * X + C b

theorem vec1_deg (a b : K) : (vec1 a b).natDegree ≤ 1 := by
  unfold vec1
  compute_degree

@[simp] theorem vec1_lead (a b : K) : (vec1 a b).coeff 1 = a := by
  simp [vec1, coeff_C]

def vec2 (a b c : K) : K[X] :=
  C a * X ^ 2 + C b * X + C c

theorem vec2_deg (a b c : K) : (vec2 a b c).natDegree ≤ 2 := by
  unfold vec2
  compute_degree

@[simp] theorem vec2_lead (a b c : K) : (vec2 a b c).coeff 2 = a := by
  simp [vec2]

def vec3 (a b c d : K) : K[X] :=
  C a * X ^ 3 + C b * X ^ 2 + C c * X + C d

theorem vec3_deg (a b c d : K) : (vec3 a b c d).natDegree ≤ 3 := by
  unfold vec3
  compute_degree

@[simp] theorem vec3_lead (a b c d : K) : (vec3 a b c d).coeff 3 = a := by
  simp [vec3]

def vec4 (a b c d e : K) : K[X] :=
  C a * X ^ 4 + C b * X ^ 3 + C c * X ^ 2 + C d * X + C e

theorem vec4_deg (a b c d e : K) : (vec4 a b c d e).natDegree ≤ 4 := by
  unfold vec4
  compute_degree

@[simp] theorem vec4_lead (a b c d e : K) : (vec4 a b c d e).coeff 4 = a := by
  simp [vec4]

def vec5 (a b c d e f : K) : K[X] :=
  C a * X ^ 5 + C b * X ^ 4 + C c * X ^ 3 + C d * X ^ 2 + C e * X + C f

theorem vec5_deg (a b c d e f : K) : (vec5 a b c d e f).natDegree ≤ 5 := by
  unfold vec5
  compute_degree

@[simp] theorem vec5_lead (a b c d e f : K) : (vec5 a b c d e f).coeff 5 = a := by
  simp [vec5]

def vec6 (a b c d e f g : K) : K[X] :=
  C a * X ^ 6 + C b * X ^ 5 + C c * X ^ 4 + C d * X ^ 3 + C e * X ^ 2 + C f * X + C g

theorem vec6_deg (a b c d e f g : K) : (vec6 a b c d e f g).natDegree ≤ 6 := by
  unfold vec6
  compute_degree

@[simp] theorem vec6_lead (a b c d e f g : K) : (vec6 a b c d e f g).coeff 6 = a := by
  simp [vec6]

end Certificate

/-- One backwards step in a subresultant certificate. The consecutive input
degrees are bounded by n+2, n+1 and n. Only the middle leading coefficient
must be nonzero. The initial scaling factor is always one. -/
theorem subresultant_step [IsDomain K] (n : ℕ) (p q r : K[X]) (a b c d t : K)
    (hq : q.natDegree ≤ n + 1) (hr : r.natDegree ≤ n)
    (hb : q.coeff (n + 1) = b) (hb₀ : b ≠ 0)
    (hstep : C (b ^ 2) * p = C (a ^ 2) * r + q * (C c * X + C d))
    (hres : q.resultant r (n + 1) n = (b ^ 2) ^ n * t) :
    p.resultant q (n + 2) (n + 1) = (a ^ 2) ^ (n + 1) * t := by
  have hlin : (C c * X + C d).natDegree ≤ 1 := by compute_degree
  have he : Even ((n + 2) * (n + 1)) := by
    rw [mul_comm]
    exact Nat.even_mul_succ_self (n + 1)
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) (pow_ne_zero 2 hb₀))
  rw [← resultant_C_mul_left, hstep, resultant_add_mul_left _ q (C c * X + C d) (n + 2) (n + 1)
      (by omega) hq,
    resultant_C_mul_left, resultant_comm r q, he.neg_one_pow, one_mul,
    resultant_add_right_deg _ _ _ _ 2 hr, hb, hres, pow_succ (b ^ 2)]
  ring

/-- The last step has a constant second input. -/
theorem subresultant_end (p : K[X]) (a t : K) :
    p.resultant (C t) 1 0 = (a ^ 2) ^ 0 * t := by
  simp

end BeyondBox.Icosahedron
