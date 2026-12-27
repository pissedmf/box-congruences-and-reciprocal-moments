module

public import BeyondBox.RadicalBound.Blowup
public import BeyondBox.RadicalBound.Boundary
public import BeyondBox.RadicalBound.Exact
public import BeyondBox.RadicalBound.Family

/-!
# The integral and rational cutoffs for the given polynomial
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open GranvilleTwists OAI.NumberTheory.Vojta

def integralForm (f : Polynomial ℤ) :
    Form iHeight (fun x => (iValue f x).natAbs) f.natDegree where
  rep := iRep
  injective := iRep_injective f
  primitive := iRep_primitive
  measured := iRep_height
  coeff := Pair.coefficients f.natDegree f
  value x := congrArg Int.natAbs (iRep_value x)
  pos x := Int.natAbs_pos.mpr x.property

def binaryForm (f : Polynomial ℤ) {n : ℕ} (hn : f.natDegree ≤ n) :
    Form rHeight (fun x => (rValue f n x).natAbs) n where
  rep := rRep
  injective := rRep_injective f n
  primitive := rRep_primitive
  measured := rRep_height
  coeff := Pair.coefficients n f
  value x := congrArg Int.natAbs (rRep_value hn x)
  pos x := Int.natAbs_pos.mpr x.property

abbrev IntegralPresentation (f : Polynomial ℤ) :=
  Presented (integralForm f) (boundary f f.natDegree 1).card

abbrev BinaryPresentation (f : Polynomial ℤ) {n : ℕ} (hn : f.natDegree ≤ n) :=
  Presented (binaryForm f hn) (boundary f n 2).card

abbrev RationalPresentation (f : Polynomial ℤ) (hf : 5 ≤ f.natDegree) :=
  BinaryPresentation f (binaryDegree_bounds hf).1

variable {f : Polynomial ℤ}

/-- Adapter for the integral family in the argument-counting theorem. -/
def integralModels (hs : (f.map (Int.castRingHom ℂ)).Separable) (P : IntegralPresentation f) :
    IntegralModels f :=
  P.models (integral_degree hs)

/-- The comparison on the line for arbitrary separable binary forms.
In particular it applies to degrees three and four, where the rational
twist truncation does not have a degree gap. -/
theorem binary_estimate {n : ℕ} (hn : f.natDegree ≤ n) (hn' : n ≤ f.natDegree + 1)
    (hs : (f.map (Int.castRingHom ℂ)).Separable) (P : BinaryPresentation f hn)
    (v : TruncatedHeightInequality) :
    RadicalEstimate rHeight (rValue f n) n 2 :=
  signed_radical (P.models (binary_degree hs hn hn')) (rGrowth f hn) v

/-- Adapter for the rational family, used also when the padded degree
exceeds the affine degree by one. -/
def rationalModels (hf : 5 ≤ f.natDegree) (hs : Squarefree (f.map (Int.castRingHom ℚ)))
    (P : RationalPresentation f hf) : BinaryModels f (binaryDegree f) :=
  P.models (binary_degree (complex_separable hs)
    (binaryDegree_bounds hf).1 (binaryDegree_bounds hf).2.1)

/-- Direct form under the instances of (V) on the indicated fixed pairs. -/
theorem integral_of_fixed (hf : 3 ≤ f.natDegree)
    (hs : (f.map (Int.castRingHom ℂ)).Separable) (P : IntegralPresentation f)
    (v : (integralModels hs P).Fixed) :
    RadicalEstimate iHeight (iValue f) f.natDegree 1 ∧
      Truncation iHeight (iValue f) f.natDegree 1 :=
  signed_estimates_of_fixed (integralModels hs P) (iGrowth f) v one_pos (by decide) (by omega)

theorem rational_of_fixed (hf : 5 ≤ f.natDegree)
    (hs : Squarefree (f.map (Int.castRingHom ℚ))) (P : RationalPresentation f hf)
    (v : (rationalModels hf hs P).Fixed) :
    RadicalEstimate rHeight (rValue f (binaryDegree f)) (binaryDegree f) 2 ∧
      Truncation rHeight (rValue f (binaryDegree f)) (binaryDegree f) 2 :=
  signed_estimates_of_fixed (rationalModels hf hs P) (rGrowth f (binaryDegree_bounds hf).1)
    v (by decide) le_rfl (binaryDegree_bounds hf).2.2

/-- Small radicals and both cutoffs for the actual integral parameters. -/
theorem integral_estimates (hf : 3 ≤ f.natDegree)
    (hs : (f.map (Int.castRingHom ℂ)).Separable) (P : IntegralPresentation f)
    (v : TruncatedHeightInequality) :
    RadicalEstimate iHeight (iValue f) f.natDegree 1 ∧
      Truncation iHeight (iValue f) f.natDegree 1 :=
  integral_of_fixed hf hs P ((integralModels hs P).specialize v)

/-- Small radicals and both cutoffs for the actual primitive rational
parameters, including infinity exactly when admissible. -/
theorem rational_estimates (hf : 5 ≤ f.natDegree)
    (hs : Squarefree (f.map (Int.castRingHom ℚ))) (P : RationalPresentation f hf)
    (v : TruncatedHeightInequality) :
    RadicalEstimate rHeight (rValue f (binaryDegree f)) (binaryDegree f) 2 ∧
      Truncation rHeight (rValue f (binaryDegree f)) (binaryDegree f) 2 :=
  rational_of_fixed hf hs P ((rationalModels hf hs P).specialize v)

end BeyondBox.RadicalBound
