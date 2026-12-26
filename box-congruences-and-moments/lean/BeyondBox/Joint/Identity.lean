module

public import BeyondBox.Geometry.Pivots
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Determinant cost of a simultaneous modification

The augmented matrix argument works over any commutative ring and
requires no choice of a new basis for the full lattice.
-/

@[expose] public section

noncomputable section

open Finset Matrix IsLocalRing
open scoped Classical

namespace BeyondBox.Joint

variable {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

theorem factor (M : Matrix I I R) (X : Matrix J I R) (Y : Matrix I J R) (π : R)
    (h : ∀ i j, π ∣ (X*M) i j) :
    π ^ Fintype.card J ∣ M.det * (X*Y).det := by
  choose Z hZ using h
  have h₀ : X*M = (π • (1 : Matrix J J R)) * of Z := by
    rw [Matrix.smul_mul,Matrix.one_mul]
    ext i j
    exact hZ i j
  have ht :
      fromBlocks 1 0 X 1 * fromBlocks M (-Y) 0 (X*Y) =
      fromBlocks 1 0 0 (π • (1 : Matrix J J R)) * fromBlocks M (-Y) (of Z) 0 := by
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp [h₀]
  have hh := congrArg Matrix.det ht
  rw [det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,det_mul,
      det_fromBlocks_zero₂₁,det_smul] at hh
  simp only [det_one,mul_one,one_mul] at hh
  exact ⟨_,hh⟩

theorem joint (M : Matrix I I R) (X : Matrix J I R) (Y : Matrix I J R) (π : R)
    (h : ∀ i j, π ∣ (X*M) i j) (hu : IsUnit (X*Y).det) :
    π ^ Fintype.card J ∣ M.det :=
  hu.dvd_mul_right.mp (factor M X Y π h)

end BeyondBox.Joint
