module

public import BeyondBox.RadicalBound.Arguments
public import BeyondBox.RadicalBound.Source
public import BeyondBox.GranvilleCount.Arguments

/-!
# From fixed models to the two argument-counting families
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open GranvilleTwists OAI.NumberTheory.Vojta

/-- The two geometric inputs for the integral parametrization. -/
abbrev IntegralModels (f : Polynomial ℤ) :=
  Models (iHeight (f := f)) (fun x => (iValue f x).natAbs) f.natDegree 1

/-- The two geometric inputs for projective arguments. -/
abbrev BinaryModels (f : Polynomial ℤ) (n : ℕ) :=
  Models (rHeight (f := f) (n := n)) (fun x => (rValue f n x).natAbs) n 2

/-- A family for the integral argument count with its actual polynomial
values, absolute heights and both truncation estimates supplied. -/
def integralFamily (f : Polynomial ℤ) (hf : 3 ≤ f.natDegree)
    (M : IntegralModels f) (v : TruncatedHeightInequality) :
    GranvilleCount.Family (IArg f) f.natDegree 1 where
  F := iValue f
  H := iHeight
  growth := iGrowth f
  radial := (M.estimates (iGrowth f) v).2
  pointwise := (M.estimates (iGrowth f) v).1
  pos := by decide
  dimension := by decide
  gap := by omega

/-- At all binary degrees strictly above four the same estimates produce
a family on positive-denominator representatives, with infinity included
exactly when the homogeneous value is nonzero. -/
def binaryFamily (f : Polynomial ℤ) {n : ℕ} (hn : f.natDegree ≤ n) (hn' : 4 < n)
    (M : BinaryModels f n) (v : TruncatedHeightInequality) :
    GranvilleCount.Family (RArg f n) n 2 where
  F := rValue f n
  H := rHeight
  growth := rGrowth f hn
  radial := (M.estimates (rGrowth f hn) v).2
  pointwise := (M.estimates (rGrowth f hn) v).1
  pos := by decide
  dimension := by decide
  gap := by omega

/-- Twice the genus plus two, using the degree of the original polynomial. -/
def binaryDegree (f : Polynomial ℤ) := 2 * ((f.natDegree - 1) / 2 + 1)

theorem binaryDegree_bounds {f : Polynomial ℤ} (hf : 5 ≤ f.natDegree) :
    f.natDegree ≤ binaryDegree f ∧ binaryDegree f ≤ f.natDegree + 1 ∧
      4 < binaryDegree f := by
  unfold binaryDegree
  omega

def rationalFamily (f : Polynomial ℤ) (hf : 5 ≤ f.natDegree)
    (M : BinaryModels f (binaryDegree f)) (v : TruncatedHeightInequality) :
    GranvilleCount.Family (RArg f (binaryDegree f)) (binaryDegree f) 2 :=
  binaryFamily f (binaryDegree_bounds hf).1 (binaryDegree_bounds hf).2.2 M v

/-- The added factor of the denominator in odd degree removes infinity. -/
theorem affine_of_odd {f : Polynomial ℤ} (hodd : Odd f.natDegree)
    (x : RArg f (binaryDegree f)) : GranvilleTwists.affine x := by
  obtain ⟨k, hk⟩ := hodd
  have hd : f.natDegree < binaryDegree f := by unfold binaryDegree; omega
  intro hx
  apply x.property
  rw [hx, binary]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hd

end BeyondBox.RadicalBound
