module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Equal-norm Jacobians, adjunction and vertex discrepancies
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d t k : ℕ} {K : Type*} [Field K]

/-- Dependence among the gradients of the t-1 equations
Q(x_i)-Q(x_1) corresponds to weights summing to zero. -/
def RegularBlocks (g : (Fin d → K) → Fin d → K) (x : Fin t → Fin d → K) : Prop :=
  ∀ a : Fin t → K, (∑ i, a i) = 0 → (∀ i j, a i * g (x i) j = 0) → ∀ i, a i = 0

theorem regular_blocks {g : (Fin d → K) → Fin d → K} {x : Fin t → Fin d → K}
    (hg : ∀ z, g z = 0 → z = 0)
    (hx : ∀ i j, x i = 0 → x j = 0 → i = j) : RegularBlocks g x := by
  intro a hs ha i
  have h (l : Fin t) (hl : a l ≠ 0) : x l = 0 :=
    hg _ (funext fun j => (mul_eq_zero.mp (ha l j)).resolve_left hl)
  by_contra hi
  have he : (∑ j, a j) = a i := by
    refine sum_eq_single_of_mem i (mem_univ _) fun j _ hj => ?_
    by_contra hj'
    exact hj (hx j i (h j hj') (h i hi))
  exact hi (he.symm.trans hs)

theorem singular_blocks {g : (Fin d → K) → Fin d → K} {x : Fin t → Fin d → K}
    (hg : g 0 = 0) {i j : Fin t} (hne : i ≠ j) (hi : x i = 0) (hj : x j = 0) :
    ¬RegularBlocks g x := by
  intro h
  let a : Fin t → K := fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)
  have hs : (∑ l, a l) = 0 := by simp [a, sum_sub_distrib]
  have hz : ∀ l b, a l * g (x l) b = 0 := by
    intro l b
    by_cases hl : l = i
    · subst l
      simp [hi, hg]
    by_cases hl' : l = j
    · subst l
      simp [hj, hg]
    simp [a, hl, hl']
  have hi' := h a hs hz i
  simp [a, hne] at hi'

/-- A nonzero isotropic block still has a free nonzero partial after
dehomogenization, by the zero-level Euler identity. -/
theorem free_partial {x g : Fin d → K} {p : Fin d} (hp : x p ≠ 0)
    (he : (∑ i, x i * g i) = 0) (hg : g ≠ 0) : ∃ i, i ≠ p ∧ g i ≠ 0 := by
  by_contra! hn
  apply hg
  funext i
  by_cases hi : i = p
  · subst i
    rw [sum_eq_single_of_mem p (mem_univ _) (fun j _ hj => by rw [hn j hj, mul_zero])] at he
    exact (mul_eq_zero.mp he).resolve_left hp
  exact hn i hi

/-- Every real projective point of the equal-level locus is regular for
a positive definite quadratic form with nonsingular gradient. -/
theorem real_regular {Q : (Fin d → ℝ) → ℝ} {g : (Fin d → ℝ) → Fin d → ℝ}
    (h0 : Q 0 = 0) (hq : ∀ z, z ≠ 0 → 0 < Q z) (hg : ∀ z, g z = 0 → z = 0)
    {x : Fin t → Fin d → ℝ} (hc : ∀ i j, Q (x i) = Q (x j)) (hn : ∃ i, x i ≠ 0) :
    RegularBlocks g x := by
  obtain ⟨i, hi⟩ := hn
  apply regular_blocks hg
  intro j l hj _
  have h := hq _ hi
  rw [hc i j, hj, h0] at h
  exact (lt_irrefl _ h).elim

/-- Cone dimensions differ by one. The zero fibre has the product dimension. -/
theorem cone_dimensions (d t : ℕ) :
    (d : ℤ)*t - (t-1 : ℤ) = ((d : ℤ)-1)*t + 1 := by ring

theorem two_zero_codimension (hd : 3 ≤ d) (t : ℕ) :
    ((d : ℤ)-1)*((t : ℤ)-2) + 2 ≤ (d : ℤ)*t - (t-1 : ℤ) := by
  have hd' : (3 : ℤ) ≤ d := by exact_mod_cast hd
  linarith

def canonicalDegree (d t : ℕ) : ℤ := -(d : ℤ)*t + 2*((t : ℤ)-1)

def vertexDiscrepancy (d j : ℕ) : ℤ := (d : ℤ)*j - 1 - 2*((j : ℤ)-1)

theorem adjunction (hd : d = k+2) (t : ℕ) :
    canonicalDegree d t = -((k : ℤ)*t+2) := by
  subst d
  unfold canonicalDegree
  push_cast
  ring

theorem vertex (hd : d = k+2) (j : ℕ) :
    vertexDiscrepancy d j = (k : ℤ)*j+1 := by
  subst d
  unfold vertexDiscrepancy
  push_cast
  ring

/-- The order on any further resolution adds smooth discrepancy to the
pullbacks of effective zero sections of the successive cones. -/
theorem cone_nonnegative (hd : d = k+2) {n : ℕ} (j b : Fin n → ℕ) (a : ℕ) :
    0 ≤ (a : ℤ) + ∑ i, vertexDiscrepancy d (j i) * b i := by
  apply add_nonneg (Int.natCast_nonneg _)
  apply sum_nonneg
  intro i _
  rw [vertex hd]
  exact mul_nonneg (add_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
    zero_le_one) (Int.natCast_nonneg _)

end BeyondBox.SphereBands
