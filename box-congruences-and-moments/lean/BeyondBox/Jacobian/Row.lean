module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Derivation.Basic

/-!
# Degree loss after replacing one row by a constant row

In each determinant term the constant row costs no degree. If it uses
the short column the term vanishes. Otherwise the short column forces
a strict loss among the remaining rows.
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix
open scoped Classical

namespace BeyondBox.Jacobian

variable {ι F : Type*} [DecidableEq ι] [Fintype ι] [Field F]
  {A : Matrix ι ι F[X]} {a : ℕ} {i r : ι}

theorem term (ha : 0 < a) (hn : 2 ≤ Fintype.card ι)
    (hb : ∀ j k, (A j k).natDegree ≤ a)
    (hc : ∀ j, (A j r).natDegree < a)
    (hw : ∀ k, (A i k).natDegree = 0) (hz : A i r = 0)
    (σ : Equiv.Perm ι) :
    (∏ j, A (σ j) j).natDegree < (Fintype.card ι - 1) * a := by
  by_cases h : σ r = i
  · rw [prod_eq_zero (mem_univ r) (by rw [h,hz]),natDegree_zero]
    exact Nat.mul_pos (by omega) ha
  let l := σ.symm i
  have he : σ l = i := σ.apply_symm_apply _
  have hr : r ≠ l := fun h' => h (h' ▸ he)
  refine (natDegree_prod_le _ _).trans_lt ?_
  rw [← add_sum_erase _ _ (mem_univ l), he, hw, zero_add]
  have hs : (∑ j ∈ univ.erase l, (A (σ j) j).natDegree) < ∑ _j ∈ univ.erase l, a :=
    sum_lt_sum (fun j _ => hb _ _) ⟨r,mem_erase.mpr ⟨hr,mem_univ _⟩,hc _⟩
  simpa [card_erase_of_mem] using hs

theorem degree_loss (ha : 0 < a) (hn : 2 ≤ Fintype.card ι)
    (hb : ∀ j k, (A j k).natDegree ≤ a)
    (hc : ∀ j, (A j r).natDegree < a)
    (hw : ∀ k, (A i k).natDegree = 0) (hz : A i r = 0) :
    A.det.natDegree < (Fintype.card ι - 1) * a := by
  have hp : 0 < (Fintype.card ι - 1) * a := Nat.mul_pos (by omega) ha
  rw [Matrix.det_apply']
  refine lt_of_le_of_lt (b := (Fintype.card ι - 1) * a - 1)
    (natDegree_sum_le_of_forall_le _ _ ?_) (by omega)
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  exact Nat.le_sub_one_of_lt (term ha hn hb hc hw hz σ)

theorem obstruction (ha : 0 < a) (hn : 2 ≤ Fintype.card ι) (hd : A.det ≠ 0)
    (hb : ∀ j k, (A j k).natDegree ≤ a)
    (hc : ∀ j, (A j r).natDegree < a)
    (v : ι → F[X]) (hv : (Fintype.card ι - 1) * a ≤ (v i).natDegree)
    (hw : ∀ k, (∑ j, v j * A j k).natDegree = 0) (hz : ∑ j, v j * A j r = 0) : False := by
  let w := ∑ j, v j • A j
  have he (k) : w k = ∑ j, v j * A j k := by simp [w]
  have hw' (k) : (w k).natDegree = 0 := by rw [he,hw]
  have hb' (j k) : ((A.updateRow i w) j k).natDegree ≤ a := by
    by_cases hj : j = i
    · rw [hj,updateRow_self,hw']; exact Nat.zero_le _
    rw [updateRow_ne hj]
    exact hb _ _
  have hc' (j) : ((A.updateRow i w) j r).natDegree < a := by
    by_cases hj : j = i
    · rw [hj,updateRow_self,hw']; exact ha
    rw [updateRow_ne hj]
    exact hc _
  have hne : v i ≠ 0 := ne_zero_of_natDegree_gt
    (lt_of_lt_of_le (Nat.mul_pos (by omega) ha) hv)
  have hl := degree_loss ha hn hb' hc' (i := i)
    (by rw [updateRow_self]; exact hw') (by rw [updateRow_self,he,hz])
  rw [show (A.updateRow i w).det = v i * A.det from det_updateRow_sum A i v,
    natDegree_mul hne hd] at hl
  omega

end BeyondBox.Jacobian
