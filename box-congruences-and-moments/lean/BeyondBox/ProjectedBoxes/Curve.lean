module

public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fin.VecNotation

/-!
# The preliminary reduction from a second equation to a plane curve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open Polynomial

/-- Write the surface as uY-v=0. Clearing denominators preserves an
independent equation because u and v generate the unit ideal. -/
theorem cleared_ne {R : Type*} [CommRing R] {u v : R} (huv : IsCoprime u v)
    {P : R[X]} (h : ¬ C u * X - C v ∣ P) : (P.scaleRoots u).eval v ≠ 0 := by
  intro he
  have hc : IsCoprime (C u * X - C v) (C u) := by
    obtain ⟨s,t,ht⟩ := huv.map (C : R →+* R[X])
    refine ⟨-t,s+t*X,?_⟩
    linear_combination ht
  have hd : X - C v ∣ P.scaleRoots u := dvd_iff_isRoot.mpr he
  have hd' := eval₂_dvd C (C u * X) hd
  rw [eval₂_sub, eval₂_X, eval₂_C, scaleRoots_eval₂_mul, show P.eval₂ C X = P by exact P.comp_X] at hd'
  exact h (hc.pow_right.dvd_of_dvd_mul_left hd')

abbrev Plane (K : Type*) [CommSemiring K] := MvPolynomial (Fin 2) K

section Degree

open MvPolynomial

variable {K : Type*} [Field K]

theorem cleared_degree {u v : Plane K} (hu : u.totalDegree ≤ 1) (hv : v.totalDegree ≤ 2)
    {P : Polynomial (Plane K)} {D : ℕ} (hD : P.natDegree ≤ D)
    (hP : ∀ i ∈ P.support, (P.coeff i).totalDegree ≤ D) :
    ((P.scaleRoots u).eval v).totalDegree ≤ 3*D := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply totalDegree_finsetSum_le
  intro i hi
  have hi' := P.support_scaleRoots_le u hi
  have hd := Polynomial.le_natDegree_of_mem_supp i hi'
  rw [Polynomial.coeff_scaleRoots]
  apply (totalDegree_mul _ _).trans
  apply (add_le_add ((totalDegree_mul _ _).trans (add_le_add (hP i hi')
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hu))))
    ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hv))).trans
  omega

def axis (a c : K) (i : Fin 2) : Plane K :=
  MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.C c

def den (b d : K) := MvPolynomial.C b * axis 1 d 1
def num (a c d l : K) := MvPolynomial.C l + axis (-a) (-c) 0 * axis 1 d 1

theorem axis_degree (a c : K) (i : Fin 2) : (axis a c i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp

theorem den_num {a b c d l : K} (hb : b ≠ 0) (hl : l ≠ 0) :
    IsCoprime (den b d) (num a c d l) := by
  let e := (MvPolynomial.C : K →+* Plane K)
  have h₁ : e b⁻¹ * e b = 1 := by rw [← map_mul, inv_mul_cancel₀ hb, map_one]
  have h₂ : e l⁻¹ * e l = 1 := by rw [← map_mul, inv_mul_cancel₀ hl, map_one]
  refine ⟨-e l⁻¹ * axis (-a) (-c) 0 * e b⁻¹,e l⁻¹,?_⟩
  change _ * (e b * axis 1 d 1) + _ * (e l + axis (-a) (-c) 0 * axis 1 d 1) = _
  linear_combination h₂ - (e l⁻¹ * axis (-a) (-c) 0 * axis 1 d 1) * h₁

end Degree

variable {K : Type*} [Field K] {a b c d l : K}

/-- An equation independent of the surface, written as a polynomial in Y
over the plane-coordinate ring, produces a nonzero bounded-degree equation
on every projection (x,z). -/
theorem reduce_to_curve (hb : b ≠ 0) (hl : l ≠ 0) {P : Polynomial (Plane K)}
    {D : ℕ} (hD : P.natDegree ≤ D) (hP : ∀ i ∈ P.support, (P.coeff i).totalDegree ≤ D)
    (hi : ¬ C (den b d) * X - C (num a c d l) ∣ P) :
    ∃ Q : Plane K, Q ≠ 0 ∧ Q.totalDegree ≤ 3*D ∧ ∀ x y z : K,
      (a*x + b*y + c) * (z+d) = l →
      P.eval₂ (MvPolynomial.eval ![x,z]) y = 0 → MvPolynomial.eval ![x,z] Q = 0 := by
  refine ⟨_, cleared_ne (den_num hb hl) hi, cleared_degree ?_ ?_ hD hP, ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact axis_degree ..)
  · apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans
      (add_le_add (axis_degree ..) (axis_degree ..)))
  · intro x y z he hp
    have hx : MvPolynomial.eval ![x,z] (num a c d l) =
        MvPolynomial.eval ![x,z] (den b d) * y := by
      simp [num,den,axis]
      linear_combination -he
    rw [← eval₂_at_apply, hx]
    exact scaleRoots_eval₂_eq_zero _ hp

end BeyondBox.ProjectedBoxes
