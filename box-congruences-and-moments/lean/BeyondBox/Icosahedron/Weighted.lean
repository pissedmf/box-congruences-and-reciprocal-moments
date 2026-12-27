module

public import BeyondBox.Icosahedron.Quintic

/-!
# The cubic coefficients of the integral branch form
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*} [CommRing K]

def R₀ (D U : K) : K :=
  16 * D ^ 2 * U ^ 7 + 840 * D ^ 3 * U ^ 6 + 13624 * D ^ 4 * U ^ 5 +
    68280 * D ^ 5 * U ^ 4 + 91032 * D ^ 6 * U ^ 3 - 54720 * D ^ 7 * U ^ 2 -
    109600 * D ^ 8 * U + 24000 * D ^ 9

def R₁ (D U : K) : K :=
  332 * D ^ 2 * U ^ 4 + 9240 * D ^ 3 * U ^ 3 + 44284 * D ^ 4 * U ^ 2 +
    36240 * D ^ 5 * U - 28400 * D ^ 6

def R₂ (D U : K) : K :=
  -4 * U ^ 3 - 90 * D * U ^ 2 + 1386 * D ^ 2 * U + 6480 * D ^ 3

theorem R_cubic (D U V : K) :
    R D U V = R₀ D U + R₁ D U * V + R₂ D U * V ^ 2 - 27 * V ^ 3 := rfl

def RPoly (D U : K) : K[X] := R (C D) (C U) X

@[simp] theorem eval_RPoly (D U V : K) : (RPoly D U).eval V = R D U V := by
  simp [RPoly, R]

theorem RPoly_cubic (D U : K) :
    RPoly D U = C (R₀ D U) + C (R₁ D U) * X + C (R₂ D U) * X ^ 2 - 27 * X ^ 3 := by
  simp [RPoly, R, R₀, R₁, R₂, map_ofNat]

theorem FPoly_cubic (u : K) :
    FPoly u = C (F₀ u) + C (F₁ u) * X + C (F₂ u) * X ^ 2 - 27 * X ^ 3 := by
  simp [FPoly, F, F₀, F₁, F₂, map_ofNat]

theorem R₀_weight (t D U : K) : R₀ (t * D) (t * U) = t ^ 9 * R₀ D U := by
  unfold R₀
  ring

theorem R₁_weight (t D U : K) : R₁ (t * D) (t * U) = t ^ 6 * R₁ D U := by
  unfold R₁
  ring

theorem R₂_weight (t D U : K) : R₂ (t * D) (t * U) = t ^ 3 * R₂ D U := by
  unfold R₂
  ring

theorem R₀_eq {L : Type*} [Field L] (D U : L) (hD : D ≠ 0) :
    R₀ D U = D ^ 9 * F₀ (U / D) := by
  have h : R₀ 1 (U / D) = F₀ (U / D) := by simp [R₀, F₀]
  rw [← h, ← R₀_weight, mul_one, mul_div_cancel₀ U hD]

theorem R₁_eq {L : Type*} [Field L] (D U : L) (hD : D ≠ 0) :
    R₁ D U = D ^ 6 * F₁ (U / D) := by
  have h : R₁ 1 (U / D) = F₁ (U / D) := by simp [R₁, F₁]
  rw [← h, ← R₁_weight, mul_one, mul_div_cancel₀ U hD]

theorem R₂_eq {L : Type*} [Field L] (D U : L) (hD : D ≠ 0) :
    R₂ D U = D ^ 3 * F₂ (U / D) := by
  have h : R₂ 1 (U / D) = F₂ (U / D) := by simp [R₂, F₂]
  rw [← h, ← R₂_weight, mul_one, mul_div_cancel₀ U hD]

end BeyondBox.Icosahedron
