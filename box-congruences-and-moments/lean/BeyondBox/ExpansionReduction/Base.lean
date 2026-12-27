module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Plane section conventions and the geometric plane estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate Pointwise

variable {K : Type*} [Field K]

/-- The first input of a bivariate polynomial is the outer variable. -/
abbrev value (F : K[X][Y]) (x y : K) : K := F.evalEval y x

/-- The univariate polynomial on fixing the second argument. -/
abbrev sectionAt (F : K[X][Y]) (y : K) : K[X] := F.map (evalRingHom y)

lemma sectionAt_eval (F : K[X][Y]) (y x : K) :
    (sectionAt F y).eval x = value F x y := map_evalRingHom_eval y x F

/-- Separate degree bounds, equivalent to total degree at most a bounded multiple of d. -/
def BoxDeg (F : K[X][Y]) (d : ℕ) : Prop :=
  F.natDegree ≤ d ∧ (Bivariate.swap F).natDegree ≤ d

/-- Substitution of two polynomial coordinates. -/
abbrev along (U V : K[X]) : K[X][Y] →+* K[X] :=
  eval₂RingHom (compRingHom V) U

/-- No nonconstant polynomial parametrization into this plane curve. -/
def PathFree (F : K[X][Y]) : Prop :=
  ∀ U V : K[X], along U V F = 0 → U.natDegree = 0 ∧ V.natDegree = 0

/-- A polynomial in one row coordinate plus a polynomial in the other. -/
def ShiftForm (F : K[X][Y]) : Prop :=
  ∃ Q T : K[X], F = (Q.map C).comp (X + C T)

/-- The regular parameter set for the chosen outer degree. -/
def good (F : K[X][Y]) (B : Finset K) : Finset K :=
  B.filter fun y => F.leadingCoeff.eval y ≠ 0

variable (p : ℕ) [Fact p.Prime]

abbrev Geo := AlgebraicClosure (ZMod p)

abbrev up : ZMod p →+* Geo p := algebraMap (ZMod p) (Geo p)

abbrev twist (F : (Geo p)[X][Y]) : (Geo p)[X][Y] :=
  F.map (mapRingHom (FiniteField.frobeniusAlgHom (ZMod p) (Geo p)).toRingHom)

def sites (A B : Finset (ZMod p)) (F : (Geo p)[X][Y]) :=
  (A ×ˢ B).filter fun w => value F (up p w.1) (up p w.2) = 0

/-- The geometric plane input over the prime field. An irreducible equation is
defined over the prime field up to scalar when its ideal is Frobenius stable. -/
def PlaneEstimate (d : ℕ) (A B : Finset (ZMod p)) (R : ℝ) : Prop :=
  ∀ F : (Geo p)[X][Y], Irreducible F → F ∣ twist p F →
    PathFree F → BoxDeg F d → ((sites p A B F).card : ℝ) ≤ R

end BeyondBox.ExpansionReduction
