module

public import BeyondBox.SquareAlgebra.Moments
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Localization.NormTrace

/-!
# The integral trace determinant and the explicit change of generators
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Module Matrix NumberField
open scoped nonZeroDivisors

variable {A : Type*} [CommRing A]

def Moments (y : A) : Prop := ∀ k : ℕ, k ≤ 8 → Algebra.trace ℤ A (y^k) = powerTr k

theorem integer_moments {K : Type*} [Field K] [NumberField K] (B : Basis (Fin 5) ℚ K)
    {y : 𝓞 K} (hb : ∀ i, B i = (y : K) ^ i.val) (h : g (y : K) = 0) : Moments y := by
  intro k hk
  apply Int.cast_injective (α := ℚ)
  have he := Algebra.trace_localization ℤ ℤ⁰ (Rₘ := ℚ) (Sₘ := K) (y ^ k)
  rw [map_pow] at he
  exact he.symm.trans (power_trace B hb h hk)

def gram : Matrix (Fin 5) (Fin 5) ℤ := of fun i j => powerTr (i.val+j.val)

def indexMatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, -2, 80;
     0, 1, 0, 1, -42;
     0, 0, 1, 4, -181;
     0, 0, 0, 11, -440;
     0, 0, 0, 0, 77]

set_option maxHeartbeats 1600000 in
theorem gram_det : gram.det = (847 * (n : ℤ))^2 := by
  rw [det_succ_row_zero, Fin.sum_univ_five]
  simp only [det_succ_row_zero (n := 3), Fin.sum_univ_four, det_fin_three]
  decide

set_option maxHeartbeats 1600000 in
theorem index_det : indexMatrix.det = 847 := by
  rw [det_succ_row_zero, Fin.sum_univ_five]
  simp only [det_succ_row_zero (n := 3), Fin.sum_univ_four, det_fin_three]
  decide

theorem power_discr {y : A} (h : Moments y) :
    Algebra.discr ℤ (fun i : Fin 5 => y ^ i.val) = (847 * (n : ℤ))^2 := by
  have he : Algebra.traceMatrix ℤ (fun i : Fin 5 => y ^ i.val) = gram := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← pow_add]
    exact h _ (by omega)
  rw [Algebra.discr_def, he, gram_det]

def family (y a b : A) : Fin 5 → A := ![1, y, y^2, a, b]

theorem index_matrix_relation {y a b : A}
    (h₃ : y^3 = -2 + y + 4*y^2 + 11*a)
    (h₄ : y^4 = 80 - 42*y - 181*y^2 - 440*a + 77*b) :
    (fun i : Fin 5 => y ^ i.val) = family y a b ᵥ* indexMatrix.map (algebraMap ℤ A) := by
  funext i
  fin_cases i <;>
    simp [family, indexMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_five, h₃, h₄] <;> ring

theorem lattice_discr {y a b : A} (h : Moments y)
    (h₃ : y^3 = -2 + y + 4*y^2 + 11*a)
    (h₄ : y^4 = 80 - 42*y - 181*y^2 - 440*a + 77*b) :
    Algebra.discr ℤ (family y a b) = (n : ℤ)^2 := by
  have he := power_discr h
  rw [index_matrix_relation h₃ h₄, Algebra.discr_of_matrix_vecMul, index_det, mul_pow] at he
  exact mul_left_cancel₀ (by norm_num : (847 : ℤ)^2 ≠ 0) he

end BeyondBox.SquareAlgebra.Example
