module

public import BeyondBox.Icosahedron.Quintic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.LinearCombination

/-!
# Taylor coefficients and a divisibility identity at a double fibre
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*} [CommRing K]

def first (u v x : K) : K :=
  5*x^4 + 4*u*x^3 - (18*u + 30)*x^2 + 2*v*x - u^2 + 12*u + 25 - 3*v

def second (u v x : K) : K := 10*x^3 + 6*u*x^2 - (18*u + 30)*x + v

def residual (u x : K) : K :=
  3*x^3 + (5*u + 24)*x^2 + (u^2 - 16)*x - u^3 - 24*u^2 - 144*u - 192

def numerator (u x : K) : K := first u 0 x * Q x - P u x * (2*x - 3)

theorem numerator_eq (u v x : K) :
    numerator u x = first u v x * Q x - f u v x * (2*x - 3) := by
  unfold numerator first Q P f
  ring

set_option maxHeartbeats 5000000 in
/-- Clearing the denominator of F(u,-P/Q) exposes a square of the
critical numerator, with an explicit residual cubic. -/
theorem branch_composition (u x : K) :
    F₀ u * Q x ^ 3 - F₁ u * P u x * Q x ^ 2 + F₂ u * P u x ^ 2 * Q x +
      27 * P u x ^ 3 = numerator u x ^ 2 * residual u x := by
  unfold F₀ F₁ F₂ numerator residual first P Q
  ring

def dividedDiff (u v x : K) : K :=
  Q x ^ 2 * F₁ u + Q x * F₂ u * (v * Q x - P u x) -
    27 * ((v * Q x) ^ 2 - v * Q x * P u x + P u x ^ 2)

theorem branch_divisibility (u v x : K) :
    Q x ^ 3 * F u v = numerator u x ^ 2 * residual u x + f u v x * dividedDiff u v x := by
  rw [← branch_composition, f_eq]
  unfold F dividedDiff
  ring

theorem eval_first (u v x : K) :
    (fPoly u v).derivative.eval x = first u v x := by
  simp [fPoly, f, first, derivative_pow]
  ring

theorem eval_second (u v x : K) :
    (fPoly u v).derivative.derivative.eval x = 2 * second u v x := by
  simp [fPoly, f, second, derivative_pow]
  ring

end BeyondBox.Icosahedron
