module

public import BeyondBox.Smooth.Minors

/-!
# A complementary-minor obstruction to motion

It suffices to complete the leading gradient rows by constant rows
at infinity and to split the gradient matrix along the affine line.
-/

@[expose] public section

noncomputable section

open Finset Matrix Polynomial
open scoped Classical

namespace BeyondBox.Smooth

variable {σ η F : Type*} [Fintype σ] [Fintype η] [DecidableEq σ] [DecidableEq η]
  [Field F] {M : Matrix σ (σ ⊕ η) F[X]} {U : Matrix (σ ⊕ η) σ F[X]}
  {B : Matrix (σ ⊕ η) η F[X]} {v : (σ ⊕ η) → F[X]} {a : ℕ}

def liftRows (T : Matrix η (σ ⊕ η) F) : Matrix η (σ ⊕ η) F[X] :=
  T.map C

omit [DecidableEq σ] [DecidableEq η] in
theorem bound (T : Matrix η (σ ⊕ η) F) (j : η) (h : ∀ i, (B i j).natDegree ≤ a) :
    ∀ i, ((liftRows T * B) i j).natDegree ≤ a := by
  intro i
  rw [Matrix.mul_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_mul_le.trans ?_
  simpa [liftRows] using h k

theorem top (T : Matrix η (σ ⊕ η) F) (d : σ → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ d i)
    (ht : (fromRows (Matrix.of fun i j => (M i j).coeff (d i)) T).det ≠ 0) :
    (fromRows M (liftRows T)).det ≠ 0 ∧
    ∑ i, d i ≤ (fromRows M (liftRows T)).det.natDegree := by
  let e : σ ⊕ η → ℕ := Sum.elim d (fun _ => 0)
  have hb (i j) : (fromRows M (liftRows T) i j).natDegree ≤ e i := by
    cases i with
    | inl l => exact h l j
    | inr r => simp [liftRows]
  have he : (Matrix.of fun i j => (fromRows M (liftRows T) i j).coeff (e i)) =
      fromRows (Matrix.of fun i j => (M i j).coeff (d i)) T := by
    ext i j
    cases i <;> simp [e,liftRows]
  have hc : (fromRows M (liftRows T)).det.coeff (∑ i, d i) ≠ 0 := by
    rw [show ∑ i, d i = ∑ i, e i by simp [Fintype.sum_sum_type,e],top_det _ hb,he]
    exact ht
  exact ⟨fun h' => hc (by rw [h',coeff_zero]),le_natDegree_of_ne_zero hc⟩

theorem no_lift (hu : M * U = 1) (hb : M * B = 0) (hd : (fromCols U B).det ≠ 0)
    (hv : M *ᵥ v = 0) (hne : v ≠ 0)
    (hc : ∀ i j, (B i j).natDegree ≤ a) (hs : ∀ i, (v i).natDegree < a)
    (T : Matrix η (σ ⊕ η) F) (d : σ → ℕ) (hr : Fintype.card η * a ≤ ∑ i, d i)
    (h : ∀ i j, (M i j).natDegree ≤ d i)
    (ht : (fromRows (Matrix.of fun i j => (M i j).coeff (d i)) T).det ≠ 0) : False := by
  obtain ⟨j,hj⟩ := replace hu hb hd hv hne
  obtain ⟨hz,hl⟩ := top T d h ht
  have he := split_det hu (tangent hb hv j) (liftRows T)
  have hb' (i k) : ((liftRows T * B.updateCol j v) i k).natDegree ≤ a := by
    refine bound _ k (fun l => ?_) i
    by_cases hk : k = j
    · rw [hk,updateCol_self]
      exact (hs l).le
    rw [updateCol_ne hk]
    exact hc _ _
  have hs' (i) : ((liftRows T * B.updateCol j v) i j).natDegree < a := by
    have ha := hs (Sum.inr j)
    exact (bound _ j (a := a-1) (fun l => by
      rw [updateCol_self]
      exact Nat.le_sub_one_of_lt (hs l)) i).trans_lt (by omega)
  have hs'' := short_det hb' hs'
  rw [← he,natDegree_mul hz hj] at hs''
  omega

end BeyondBox.Smooth
