module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Simultaneous determinant operations on selected rows
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Classical

namespace BeyondBox.SphereRestriction

variable {K : Type*} [Field K] {n : ℕ}

omit [Field K] in
lemma matrix_row (f : Fin n → Fin n → K) (i : Fin n) : Matrix.of f i = f i := rfl

/-- Replace selected rows by combinations of their own row and the original
rows outside the selected set. -/
theorem det_shear (A B : Matrix (Fin n) (Fin n) K) (s : Finset (Fin n)) (d : Fin n → K)
    (hout : ∀ j ∉ s, B j = A j)
    (hin : ∀ i ∈ s, ∃ (t : Finset (Fin n)) (c : Fin n → K),
      (∀ j ∈ t, j ∉ s) ∧ B i = d i • A i + ∑ j ∈ t, c j • A j) :
    B.det = (∏ i ∈ s, d i) * A.det := by
  induction s using Finset.induction_on generalizing B with
  | empty =>
    have h : B = A := by
      ext i j
      rw [hout i (notMem_empty _)]
    simp [h]
  | @insert i s hi ih =>
    let C := B.updateRow i (A i)
    have hC : ∀ j ∉ s, C j = A j := by
      intro j hj
      by_cases he : j = i
      · subst j; exact updateRow_self
      exact (updateRow_ne he).trans (hout _ (by simp [he, hj]))
    have hdet : C.det = (∏ j ∈ s, d j) * A.det := by
      apply ih C hC
      intro j hj
      obtain ⟨t, c, ht, he⟩ := hin j (mem_insert_of_mem hj)
      refine ⟨t, c, fun k hk hks => ht _ hk (mem_insert_of_mem hks), ?_⟩
      exact (updateRow_ne (show j ≠ i by rintro rfl; contradiction)).trans he
    obtain ⟨t, c, ht, he⟩ := hin i (mem_insert_self ..)
    have hit : i ∉ t := fun h => ht _ h (mem_insert_self ..)
    have hsum : (∑ j ∈ t, c j • C j) = ∑ j ∈ t, c j • A j := by
      exact sum_congr rfl fun j hj => by
        rw [hC j (fun h => ht _ hj (mem_insert_of_mem h))]
    have hback : C.updateRow i (B i) = B := by
      ext j k
      by_cases h : j = i
      · subst j; simp
      · simp [C, h]
    have h := det_updateRow_sum_aux C t hit c (d i)
    rw [hC i hi, hsum, ← he, hback, smul_eq_mul, hdet, ← mul_assoc] at h
    rw [prod_insert hi]
    exact h

/-- Subtraction of a common first value row preserves the Jacobian. -/
theorem det_differences (A : Matrix (Fin n) (Fin n) K) (s : Finset (Fin n))
    (i₀ : Fin n) (h₀ : i₀ ∉ s) :
    (Matrix.of (fun i => if i ∈ s then A i - A i₀ else A i)).det = A.det := by
  let B := Matrix.of (fun i => if i ∈ s then A i - A i₀ else A i)
  have h : B.det = (∏ _i ∈ s, (1:K)) * A.det := by
    apply det_shear
    · intro i hi
      simp [B, matrix_row, hi]
    · intro i hi
      refine ⟨{i₀}, fun _ => -1, ?_, ?_⟩
      · simpa using h₀
      · simp [B, matrix_row, hi, sub_eq_add_neg]
  simpa using h

end BeyondBox.SphereRestriction
