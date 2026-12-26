module

public import BeyondBox.Smooth.Block
public import BoxMoments.Polynomial.Moving

/-!
# Leading coefficients of polynomial determinants

Each row has its own degree budget. A short column forces a
strict loss in the common degree case.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
  {A : Matrix ι ι F[X]} {a : ℕ}

theorem top_det (d : ι → ℕ) (h : ∀ i j, (A i j).natDegree ≤ d i) :
    A.det.coeff (∑ i, d i) = (Matrix.of fun i j => (A i j).coeff (d i)).det := by
  rw [Matrix.det_apply',Matrix.det_apply',finsetSum_coeff]
  refine sum_congr rfl fun σ _ => ?_
  rw [coeff_intCast_mul,← Equiv.sum_comp σ d,
    BoxMoments.Grid.coeff_prod _ _ (fun i => d (σ i)) (fun i _ => h _ _)]
  rfl

theorem short_det {j : ι} (hd : ∀ i k, (A i k).natDegree ≤ a)
    (hs : ∀ i, (A i j).natDegree < a) :
    A.det.natDegree < Fintype.card ι * a := by
  have ha : 0 < a := (Nat.zero_le _).trans_lt (hs j)
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have hp := Nat.mul_pos hn ha
  rw [Matrix.det_apply']
  refine lt_of_le_of_lt (b := Fintype.card ι * a - 1)
    (natDegree_sum_le_of_forall_le _ _ ?_) (by omega)
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  refine Nat.le_sub_one_of_lt ((natDegree_prod_le _ _).trans_lt ?_)
  have hx : (∑ i, (A (σ i) i).natDegree) < ∑ _i : ι, a :=
    sum_lt_sum (fun _ _ => hd _ _) ⟨j,mem_univ _,hs _⟩
  simpa using hx

end BeyondBox.Smooth
