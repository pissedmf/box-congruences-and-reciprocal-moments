module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Specializations and one-coordinate lines preserve the degree bound
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {ι L : Type} [Field L]

/-- Over an infinite field, a nonzero polynomial has a nonzero value. -/
theorem witness [Infinite L] {P : MvPolynomial ι L} (hp : P ≠ 0) :
    ∃ x, eval x P ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x => by rw [h, map_zero])

/-- Substitute affine linear polynomials for the coordinates. -/
theorem affine_degree (P : MvPolynomial ι L) (z : ι → MvPolynomial ι L)
    (hz : ∀ i, (z i).totalDegree ≤ 1) :
    (eval₂ C z P).totalDegree ≤ P.totalDegree := by
  rw [eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun i _ => ?_).trans (le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hz i))

theorem along_degree (P : MvPolynomial ι L) (z : ι → Polynomial L)
    (hz : ∀ i, (z i).natDegree ≤ 1) :
    (eval₂ Polynomial.C z P).natDegree ≤ P.totalDegree := by
  rw [eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans
    ((sum_le_sum fun i _ => ?_).trans (le_totalDegree hd))
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d i) (hz i))

variable [DecidableEq ι]

/-- Freeze the given coordinate to a constant. -/
def freeze (P : MvPolynomial ι L) (j : ι) (c : L) :=
  eval₂ C (Function.update X j (C c)) P

theorem freeze_degree (P : MvPolynomial ι L) (j : ι) (c : L) :
    (freeze P j c).totalDegree ≤ P.totalDegree := by
  apply affine_degree
  intro i
  rw [Function.update_apply]
  split <;> simp

theorem freeze_eval (P : MvPolynomial ι L) (j : ι) (c : L) (x : ι → L) :
    eval x (freeze P j c) = eval (Function.update x j c) P := by
  rw [freeze,eval₂_comp_left]
  have h : eval x ∘ Function.update (X : ι → MvPolynomial ι L) j (C c) =
      Function.update x j c := by
    funext i
    simp only [Function.comp_apply,Function.update_apply]
    split <;> simp
  rw [h, show (eval x).comp C = RingHom.id L from by ext; simp]
  rfl

/-- Restrict to the line parallel to the j-th axis through x. -/
def along (P : MvPolynomial ι L) (x : ι → L) (j : ι) :=
  eval₂ Polynomial.C (Function.update (Polynomial.C ∘ x) j Polynomial.X) P

theorem line_degree (P : MvPolynomial ι L) (x : ι → L) (j : ι) :
    (along P x j).natDegree ≤ P.totalDegree := by
  apply along_degree
  intro i
  rw [Function.update_apply]
  split <;> simp

theorem line_eval (P : MvPolynomial ι L) (x : ι → L) (j : ι) (t : L) :
    (along P x j).eval t = eval (Function.update x j t) P := by
  change Polynomial.evalRingHom t (eval₂ _ _ P) = _
  rw [eval₂_comp_left]
  have h : Polynomial.evalRingHom t ∘
      Function.update (Polynomial.C ∘ x) j Polynomial.X = Function.update x j t := by
    funext i
    simp only [Function.comp_apply,Function.update_apply]
    split <;> simp
  rw [h, show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id L from by ext; simp]
  rfl

end BeyondBox.MomentGeometry
