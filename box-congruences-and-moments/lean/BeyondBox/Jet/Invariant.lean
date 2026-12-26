module

public import BeyondBox.Jet.Triangle
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact reparametrization weight of the Wronskian
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.Jet

variable {F : Type*} [Field F] {m n : ℕ} {D B : Derivation ℤ F F}

namespace Direction

variable (U : Direction F)

def triangle (B : Derivation ℤ F F) (n : ℕ) :=
  Matrix.of (fun i j : Fin n => U.row B i.val j.val)

theorem lower (B : Derivation ℤ F F) (n : ℕ) : (U.triangle B n).IsLowerTriangular := by
  intro i j hij
  exact U.above _ _ _ hij

theorem matrix_product (hB : B ∈ U.allowed) (f : Fin n → F) (hf : ∀ i, U.Tangent (f i)) :
    matrix B f = U.triangle B n * matrix U.delta f := by
  ext i j
  rw [Matrix.mul_apply]
  let g (k : ℕ) := U.row B i.val k * jet U.delta k (f j)
  change jet B i.val (f j) = ∑ k : Fin n, g k.val
  rw [U.expansion (hf j) hB,Fin.sum_univ_eq_sum_range]
  refine sum_subset (range_mono i.isLt) ?_
  intro k _ hk
  rw [mem_range,not_lt] at hk
  rw [U.above _ _ _ hk,zero_mul]

def weight (n : ℕ) := ∑ i : Fin n, i.val

theorem weight_twice (n : ℕ) : weight n * 2 = n*(n-1) := by
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun i => i)]
  exact sum_range_id_mul_two _

theorem invariant (hB : B ∈ U.allowed) (f : Fin n → F) (hf : ∀ i, U.Tangent (f i)) :
    wronskian B f = (B U.X)^weight n * wronskian U.delta f := by
  rw [wronskian,U.matrix_product hB _ hf,Matrix.det_mul,
    Matrix.det_of_isLowerTriangular _ (U.lower _ _),wronskian]
  congr 1
  simp only [triangle,of_apply,diagonal,prod_pow_eq_pow_sum,weight]

end Direction

end BeyondBox.Jet
