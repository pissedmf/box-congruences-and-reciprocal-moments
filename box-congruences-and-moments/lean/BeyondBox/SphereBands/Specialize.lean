module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Polynomial sections and descent of their coefficients
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Module
open scoped Classical

namespace BeyondBox.SphereBands

variable {ι κ K : Type*} [Field K]

/-- Affine substitutions do not increase total degree. -/
theorem degree_section (P : MvPolynomial ι K) (g : ι → MvPolynomial κ K)
    (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (eval₂Hom C g P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [eval₂Hom_monomial, Finsupp.prod]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hm))
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (hg i)).trans_eq (Nat.mul_one _))

theorem eval_section (P : MvPolynomial ι K) (g : ι → MvPolynomial κ K)
    (z : κ → K) :
    eval z (eval₂Hom C g P) = eval (fun i => eval z (g i)) P := by
  change eval z (eval₂ C g P) = _
  rw [eval_eval₂, show (eval z).comp C = RingHom.id K by ext; simp]
  rfl

theorem cast_eval (P : MvPolynomial ι ℚ) (x : ι → ℚ) :
    ((aeval x P : ℚ) : ℂ) = aeval (fun i => (x i : ℂ)) P := by
  change algebraMap ℚ ℂ (aeval x P) = _
  rw [map_aeval, aeval_eq_eval₂Hom]
  rfl

theorem eval_complex (P : MvPolynomial ι ℚ) (x : ι → ℂ) :
    eval x (MvPolynomial.map (algebraMap ℚ ℂ) P) = aeval x P := by
  rw [eval_map]
  rfl

/-- A rational linear functional on coefficients respects rational evaluations. -/
def project (P : MvPolynomial ι ℂ) (f : ℂ →ₗ[ℚ] ℚ) : MvPolynomial ι ℚ :=
  ∑ m ∈ P.support, monomial m (f (P.coeff m))

theorem degree_project (P : MvPolynomial ι ℂ) (f : ℂ →ₗ[ℚ] ℚ) :
    (project P f).totalDegree ≤ P.totalDegree :=
  totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le m _).trans (le_totalDegree hm)

theorem eval_project (P : MvPolynomial ι ℂ) (f : ℂ →ₗ[ℚ] ℚ) (x : ι → ℚ) :
    aeval x (project P f) = f (eval (fun i => (x i : ℂ)) P) := by
  conv_rhs => rw [P.as_sum, map_sum, map_sum]
  rw [project, map_sum]
  apply sum_congr rfl
  intro m _
  rw [aeval_eq_eval, eval_monomial, eval_monomial, mul_comm, mul_comm (P.coeff m)]
  have h := f.map_smul (m.prod fun i n => x i ^ n) (P.coeff m)
  simpa [Finsupp.prod, Rat.smul_def, Rat.cast_pow] using h.symm

/-- Some rational coordinate of the coefficients keeps any specified nonzero
evaluation, even when the point itself is complex. -/
theorem project_ne {P : MvPolynomial ι ℂ} {x : ι → ℂ} (h : eval x P ≠ 0) :
    ∃ f : ℂ →ₗ[ℚ] ℚ, aeval x (project P f) ≠ 0 := by
  let b := Basis.ofVectorSpace ℚ ℂ
  let J := P.support.biUnion fun m => (b.repr (P.coeff m)).support
  by_contra! hf
  apply h
  calc
    eval x P = ∑ i ∈ J, aeval x (project P (b.coord i)) * b i := by
      conv_lhs => rw [P.as_sum, map_sum]
      simp only [project, map_sum, sum_mul]
      rw [sum_comm (s := J)]
      refine sum_congr rfl fun m hm => ?_
      have hs : (b.repr (P.coeff m)).support ⊆ J :=
        fun i hi => mem_biUnion.mpr ⟨m, hm, hi⟩
      have hc := b.linearCombination_repr (P.coeff m)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs (fun i a => a • b i)
        (fun _ _ => zero_smul ..)] at hc
      rw [eval_monomial, ← hc, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [aeval_monomial, hc, Basis.coord_apply, Algebra.smul_def, mul_right_comm]
    _ = 0 := by simp [hf]

end BeyondBox.SphereBands
