module

public import BeyondBox.Jacobian.Columns
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Splitting off the normal directions

A polynomial right inverse turns the relation of complementary
minors into a single block determinant identity.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {σ η F : Type*} [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η]
  [Field F] {M : Matrix σ (σ ⊕ η) F[X]} {U : Matrix (σ ⊕ η) σ F[X]}
  {B : Matrix (σ ⊕ η) η F[X]} {v : (σ ⊕ η) → F[X]} {a : ℕ}

theorem split_det (hu : M * U = 1) (hb : M * B = 0)
    (T : Matrix η (σ ⊕ η) F[X]) :
    (fromRows M T).det * (fromCols U B).det = (T * B).det := by
  rw [← det_mul,fromRows_mul_fromCols,hu,hb,det_fromBlocks_zero₁₂,det_one,one_mul]

theorem replace (hu : M * U = 1) (hb : M * B = 0) (hd : (fromCols U B).det ≠ 0)
    (hv : M *ᵥ v = 0) (hne : v ≠ 0) :
    ∃ j, (fromCols U (B.updateCol j v)).det ≠ 0 := by
  obtain ⟨i,hi⟩ := Jacobian.replace_column hd hne
  cases i with
  | inl i =>
    have he := congrArg (M.mulVec) ((fromCols U B).mulVec_cramer v)
    rw [mulVec_smul,hv,smul_zero,mulVec_mulVec,mul_fromCols,hu,hb,fromCols_mulVec,
      one_mulVec,zero_mulVec,add_zero] at he
    exact False.elim (hi ((cramer_apply _ _ _).symm.trans (congrFun he i)))
  | inr j =>
    refine ⟨j,?_⟩
    have he : fromCols U (B.updateCol j v) = (fromCols U B).updateCol (.inr j) v := by
      ext r k
      cases k with
      | inl i => simp [updateCol_ne]
      | inr l =>
        by_cases hl : l = j
        · simp [hl]
        simp [hl,updateCol_ne]
    rwa [he]

omit [DecidableEq σ] in
theorem tangent (hb : M * B = 0) (hv : M *ᵥ v = 0) (j : η) :
    M * B.updateCol j v = 0 := by
  rw [mul_updateCol,hb,hv]
  ext i k
  by_cases he : k = j
  · simp [he]
  simp [updateCol_ne he]

end BeyondBox.Smooth
