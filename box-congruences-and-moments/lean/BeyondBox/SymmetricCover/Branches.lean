module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The separable sextic and ramification polynomials
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.SymmetricCover

def sextic : ℚ[X] := (X ^ 2 + X + 1) ^ 3 + X ^ 2 * (X + 1) ^ 2

theorem sextic_degree : sextic.natDegree = 6 := by
  unfold sextic
  compute_degree!

theorem sextic_separable : sextic.Separable := by
  let u : ℚ[X] := -72 * X ^ 4 - 144 * X ^ 3 - 222 * X ^ 2 - 150 * X + 31
  let v : ℚ[X] := 12 * X ^ 5 + 30 * X ^ 4 + 62 * X ^ 3 + 63 * X ^ 2 + 19 * X
  have h : u * sextic + v * derivative sextic = 31 := by
    unfold u v sextic
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_one]
    norm_num
    rw [map_ofNat C 3, map_ofNat C 2]
    ring
  rw [separable_def]
  refine ⟨C (31⁻¹ : ℚ) * u, C (31⁻¹ : ℚ) * v, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_ofNat C 31, ← map_mul]
  norm_num

def jNum : ℚ[X] := (X ^ 2 + X + 1) ^ 3
def jDen : ℚ[X] := X ^ 2 * (X + 1) ^ 2

/-- Cross multiplication in the derivative of J. -/
theorem derivative_J :
    derivative jNum * jDen - jNum * derivative jDen =
      X * (X + 1) * (X ^ 2 + X + 1) ^ 2 * (2 * X + 1) * (X - 1) * (X + 2) := by
  unfold jNum jDen
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_one]
  norm_num
  rw [map_ofNat C 3, map_ofNat C 2]
  ring

theorem branch_twos :
    4 * jNum - 27 * jDen = ((2 * X + 1) * (X - 1) * (X + 2)) ^ 2 := by
  unfold jNum jDen
  ring

theorem branch_threes :
    jNum = (X ^ 2 + X + 1) ^ 3 := rfl

theorem inertia_indices :
    (2 * (3 - 1) : ℕ) = 4 ∧ 3 * (2 - 1) = 3 ∧
      2 * (2 * (3 - 1)) + 2 * (3 * (2 - 1)) = 14 ∧
      2 * 6 + 2 * 2 - 2 = 14 := by norm_num

end BeyondBox.SymmetricCover
