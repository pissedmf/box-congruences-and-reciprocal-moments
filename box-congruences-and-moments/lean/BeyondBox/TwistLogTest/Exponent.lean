module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The factor count of the split cubic over both the integers and the rationals
-/

@[expose] public section

noncomputable section

open Polynomial UniqueFactorizationMonoid Finset
open scoped Classical

namespace BeyondBox.TwistLogTest


def splitCubic (R : Type*) [CommRing R] : R[X] := X^3-X

lemma splitCubic_eval (x : ℚ) : (splitCubic ℚ).eval x = x^3-x := by
  simp [splitCubic]

/-- Count distinct normalized irreducible factors of the cubic. -/
def factorCount (R : Type*) [CommRing R] [IsDomain R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] : ℕ := (normalizedFactors (splitCubic R)).toFinset.card

private def branch {R : Type*} [CommRing R] (r : R) : R[X] := X-C r

private lemma branch_ne {R : Type*} [CommRing R] {r s : R} (h : r ≠ s) :
    branch r ≠ branch s := by
  intro he
  have ht := congrArg (fun f : R[X] => f.eval 0) he
  simp [branch] at ht
  exact h ht

private lemma branch_factors {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] (r : R) :
    normalizedFactors (branch r) = {branch r} := by
  rw [branch,normalizedFactors_irreducible (irreducible_X_sub_C r),
    (monic_X_sub_C r).normalize_eq_self]

theorem factorCount_three (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] : factorCount R = 3 := by
  have h (r : R) : branch r ≠ 0 := (monic_X_sub_C r).ne_zero
  have he : splitCubic R = branch 0 * branch 1 * branch (-1) := by
    simp only [splitCubic,branch,map_neg,map_zero,map_one]
    ring
  have hf : (normalizedFactors (splitCubic R)).toFinset =
      {branch 0,branch 1,branch (-1)} := by
    rw [he,normalizedFactors_mul (mul_ne_zero (h 0) (h 1)) (h (-1)),
      normalizedFactors_mul (h 0) (h 1),branch_factors,branch_factors,branch_factors]
    ext t
    simp
  have h0 : branch 0 ∉ ({branch 1,branch (-1)} : Finset R[X]) := by
    rw [mem_insert,mem_singleton,not_or]
    exact ⟨branch_ne (by norm_num),branch_ne (by norm_num)⟩
  have h1 : branch 1 ∉ ({branch (-1)} : Finset R[X]) :=
    fun h => branch_ne (by norm_num : (1:R) ≠ -1) (mem_singleton.mp h)
  rw [factorCount,hf,card_insert_of_notMem h0,card_insert_of_notMem h1,card_singleton]

/-- The integer polynomial convention in Petit v3. -/
def cubicExponent := factorCount ℤ

theorem exponent_three : cubicExponent = 3 := factorCount_three ℤ

/-- The rational polynomial convention in the small twists chapter agrees. -/
theorem exponent_rational : factorCount ℚ = cubicExponent :=
  (factorCount_three ℚ).trans exponent_three.symm

end BeyondBox.TwistLogTest
