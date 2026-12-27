module

public import BeyondBox.SphereBands.Cone
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The equal-norm Jacobian over characteristic zero
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

variable {K : Type*} [Field K] {d t : ℕ}

def blockQ (i : Fin t) : MvPolynomial (Fin t × Fin d) K :=
  ∑ j : Fin d, X (i,j) ^ 2

def quadricEquation (i : Fin t) : MvPolynomial (Fin (t+1) × Fin d) K :=
  blockQ i.succ - blockQ 0

theorem derivative_block (x : Fin t → Fin d → K) (i l : Fin t) (j : Fin d) :
    eval (Function.uncurry x) (pderiv (l,j) (blockQ i)) =
      if i = l then 2 * x l j else 0 := by
  rw [blockQ, map_sum, map_sum]
  by_cases e : i = l
  · subst i
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [Function.uncurry]
    intro b _ hb
    rw [pderiv_pow, pderiv_X_of_ne (by simp [hb]), mul_zero, map_zero]
  simp only [e, ↓reduceIte]
  apply sum_eq_zero
  intro a _
  rw [pderiv_pow, pderiv_X_of_ne (by simp [e]), mul_zero, map_zero]

def quadricJacobian (x : Fin (t+1) → Fin d → K) (i : Fin t)
    (p : Fin (t+1) × Fin d) := eval (Function.uncurry x) (pderiv p (quadricEquation i))

theorem derivative_equation (x : Fin (t+1) → Fin d → K) (i : Fin t)
    (l : Fin (t+1)) (j : Fin d) :
    quadricJacobian x i (l, j) =
      (if i.succ = l then 2*x l j else 0) - (if 0 = l then 2*x l j else 0) := by
  rw [quadricJacobian, quadricEquation, map_sub, map_sub, derivative_block, derivative_block]

/-- Full rank for the Jacobian of the actual t equal-norm equations.
Over the reals at a nonzero common radius the zero-block condition
is automatic. -/
theorem quadric_rank [CharZero K] {x : Fin (t+1) → Fin d → K}
    (hx : ∀ i j, x i = 0 → x j = 0 → i = j) :
    LinearIndependent K (quadricJacobian x) := by
  let g := fun z : Fin d → K => fun j => 2 * z j
  have hg : ∀ z, g z = 0 → z = 0 := by
    intro z hz
    funext j
    exact (mul_eq_zero.mp (congrFun hz j)).resolve_left (by norm_num)
  have hreg := regular_blocks hg hx
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  let c : Fin (t+1) → K := Fin.cons (-(∑ l, a l)) a
  have hs : ∑ l, c l = 0 := by rw [Fin.sum_univ_succ]; simp [c]
  have h (l : Fin (t+1)) (j : Fin d) : c l * g (x l) j = 0 := by
    have hh := congrFun ha (l,j)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      derivative_equation] at hh
    cases l using Fin.cases with
    | zero =>
      simpa [c, g, sum_mul] using hh
    | succ l =>
      simpa [c, g, (Fin.succ_ne_zero l).symm, mul_ite] using hh
  simpa [c] using hreg c hs h i.succ

theorem real_quadric_rank {R : ℝ} (hr : 0 < R) {x : Fin (t+1) → Fin d → ℝ}
    (hx : ∀ i, (∑ j, x i j^2) = R^2) :
    LinearIndependent ℝ (quadricJacobian x) := by
  apply quadric_rank
  intro i j hi _
  have he := hx i
  rw [hi] at he
  exact (pow_ne_zero 2 hr.ne' (by simpa using he.symm : R^2 = 0)).elim

end BeyondBox.SphereBands
