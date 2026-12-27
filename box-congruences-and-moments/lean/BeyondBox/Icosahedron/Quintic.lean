module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

/-!
# The Hashimoto–Tsunogai quintic and weighted branch form
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


variable {K : Type*} [CommRing K]

def Q (x : K) : K := x ^ 2 - 3 * x + 9

def P (u x : K) : K :=
  x ^ 5 + u * x ^ 4 - (6 * u + 10) * x ^ 3 +
    (-u ^ 2 + 12 * u + 25) * x + u ^ 3 + 24 * u ^ 2 + 27 * u - 24

def f (u v x : K) : K :=
  x ^ 5 + u * x ^ 4 - (6 * u + 10) * x ^ 3 + v * x ^ 2 +
    (-u ^ 2 + 12 * u + 25 - 3 * v) * x + u ^ 3 + 24 * u ^ 2 + 27 * u - 24 + 9 * v

def A₀ (u : K) : K := u ^ 2 + 15 * u + 25

def B₀ (u : K) : K := u ^ 2 + 15 * u + 57

def F₀ (u : K) : K :=
  16 * u ^ 7 + 840 * u ^ 6 + 13624 * u ^ 5 + 68280 * u ^ 4 +
    91032 * u ^ 3 - 54720 * u ^ 2 - 109600 * u + 24000

def F₁ (u : K) : K :=
  332 * u ^ 4 + 9240 * u ^ 3 + 44284 * u ^ 2 + 36240 * u - 28400

def F₂ (u : K) : K :=
  -4 * u ^ 3 - 90 * u ^ 2 + 1386 * u + 6480

def F (u v : K) : K := F₀ u + F₁ u * v + F₂ u * v ^ 2 - 27 * v ^ 3

/-- The integral form of weighted degree nine, including the fibre at D = 0. -/
def R (D U V : K) : K :=
  16 * D ^ 2 * U ^ 7 + 840 * D ^ 3 * U ^ 6 + 13624 * D ^ 4 * U ^ 5 +
    68280 * D ^ 5 * U ^ 4 + 91032 * D ^ 6 * U ^ 3 - 54720 * D ^ 7 * U ^ 2 -
    109600 * D ^ 8 * U + 24000 * D ^ 9 +
    (332 * D ^ 2 * U ^ 4 + 9240 * D ^ 3 * U ^ 3 + 44284 * D ^ 4 * U ^ 2 +
      36240 * D ^ 5 * U - 28400 * D ^ 6) * V +
    (-4 * U ^ 3 - 90 * D * U ^ 2 + 1386 * D ^ 2 * U + 6480 * D ^ 3) * V ^ 2 -
    27 * V ^ 3

def J (D U : K) : K :=
  (U ^ 2 + 15 * U * D + 25 * D ^ 2) * (U ^ 2 + 15 * U * D + 57 * D ^ 2)

def fPoly (u v : K) : K[X] := f (C u) (C v) X
def PPoly (u : K) : K[X] := P (C u) X
def QPoly : K[X] := Q X
def FPoly (u : K) : K[X] := F (C u) X

theorem f_eq (u v x : K) : f u v x = P u x + v * Q x := by
  unfold f P Q
  ring

@[simp] theorem eval_fPoly (u v x : K) : (fPoly u v).eval x = f u v x := by
  unfold fPoly f
  simp

@[simp] theorem eval_PPoly (u x : K) : (PPoly u).eval x = P u x := by
  unfold PPoly P
  simp

@[simp] theorem eval_QPoly (x : K) : QPoly.eval x = Q x := by
  unfold QPoly Q
  simp

@[simp] theorem eval_FPoly (u v : K) : (FPoly u).eval v = F u v := by
  unfold FPoly F F₀ F₁ F₂
  simp

theorem R_weight (t D U V : K) : R (t * D) (t * U) (t ^ 3 * V) = t ^ 9 * R D U V := by
  unfold R
  ring

theorem J_weight (t D U : K) : J (t * D) (t * U) = t ^ 4 * J D U := by
  unfold J
  ring

@[simp] theorem R_one (U V : K) : R 1 U V = F U V := by
  simp [R, F, F₀, F₁, F₂]

@[simp] theorem R_zero (U V : K) : R 0 U V = -V ^ 2 * (4 * U ^ 3 + 27 * V) := by
  unfold R
  ring

theorem R_eq {L : Type*} [Field L] (D U V : L) (hD : D ≠ 0) :
    R D U V = D ^ 9 * F (U / D) (V / D ^ 3) := by
  rw [← R_one, ← R_weight, mul_one, mul_div_cancel₀ U hD, mul_div_cancel₀ V (pow_ne_zero _ hD)]

theorem J_eq {L : Type*} [Field L] (D U : L) (hD : D ≠ 0) :
    J D U = D ^ 4 * (A₀ (U / D) * B₀ (U / D)) := by
  have h : J 1 (U / D) = A₀ (U / D) * B₀ (U / D) := by simp [J, A₀, B₀]
  rw [← h, ← J_weight, mul_one, mul_div_cancel₀ U hD]

end BeyondBox.Icosahedron
