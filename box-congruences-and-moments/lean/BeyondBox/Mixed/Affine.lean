module

public import BeyondBox.Curves.Scalar
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# A product of affine forms of full column rank

The left inverse is used on the whole column of coefficients at
a given order. There is no requirement that the matrix be square.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Matrix
open scoped Classical

namespace BeyondBox.Mixed

variable {ι σ F L : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ]
  [Field F] [Field L] {M : Matrix σ ι F} {b : σ → F} {t : F}

def row (M : Matrix σ ι F) (b : σ → F) (i : σ) :=
  C (b i) + ∑ j, C (M i j) * X j

def equation (M : Matrix σ ι F) (b : σ → F) (t : F) :=
  (∏ i, row M b i) - C t

def Full (M : Matrix σ ι F) := ∃ N : Matrix ι σ F, N * M = 1

omit [DecidableEq ι] in
theorem evaluation (x : ι → F) :
    eval x (equation M b t) = (∏ i, (b i + (M *ᵥ x) i)) - t := by
  simp [equation,row,Matrix.mulVec,dotProduct]

omit [DecidableEq ι] in
theorem degree (M : Matrix σ ι F) (b : σ → F) (t : F) :
    (equation M b t).totalDegree ≤ Fintype.card σ := by
  have h (s : Finset σ) : (∏ i ∈ s, row M b i).totalDegree ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,add_comm s.card]
      refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
      refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
      exact fun i _ => (totalDegree_mul _ _).trans (by simp)
  exact (totalDegree_sub _ _).trans (max_le (h univ) (by simp))

omit [Fintype ι] in
theorem remains_full (h : Full M) (φ : F →+* L) : Full (M.map φ) := by
  obtain ⟨N,hN⟩ := h
  exact ⟨N.map φ,by rw [← Matrix.map_mul,hN,Matrix.map_one _ (map_zero φ) (map_one φ)]⟩

theorem injective (h : Full M) : Function.Injective M.mulVec := by
  obtain ⟨N,hN⟩ := h
  intro x y he
  have h' := congrArg N.mulVec he
  rwa [mulVec_mulVec,mulVec_mulVec,hN,one_mulVec,one_mulVec] at h'

theorem rigid (h : Full M) (ht : t ≠ 0) (φ : F →+* L) (u : ι → Polynomial L)
    (he : eval₂Hom (Polynomial.C.comp φ) u (equation M b t) = 0) :
    ∀ j, (u j).natDegree = 0 := by
  let ψ := Polynomial.C.comp φ
  rw [equation,map_sub,map_prod,sub_eq_zero,eval₂Hom_C] at he
  have hu : IsUnit (∏ i, eval₂Hom ψ u (row M b i)) :=
    he.symm ▸ (isUnit_iff_ne_zero.mpr ht).map ψ
  intro j
  apply Nat.eq_zero_of_le_zero
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => ?_)
  have hz : (M.map φ) *ᵥ (fun l => (u l).coeff n) = 0 := by
    funext i
    have hd := Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.prod_iff.mp hu i (mem_univ _))
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)
    simpa [row,ψ,Matrix.mulVec,dotProduct,Polynomial.coeff_C,hn.ne',
      Polynomial.finsetSum_coeff] using hc
  exact congrFun (injective (remains_full h φ) (hz.trans (mulVec_zero _).symm)) j

end BeyondBox.Mixed
