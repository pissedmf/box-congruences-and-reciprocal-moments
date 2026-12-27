module

public import BeyondBox.TwistRank.Lines
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.LinearCombination

/-!
# Homogeneous binary substitution and the adjugate identity
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter
open scoped Classical

namespace BeyondBox.TwistRank

namespace Mobius

variable (M : Mobius)

theorem den_ne : M.den ≠ 0 := by
  intro h
  have he₀ := congrArg (eval (0 : ℚ)) h
  have he₁ := congrArg (eval (1 : ℚ)) h
  simp only [den,eval_add,eval_mul,eval_C,eval_X,eval_zero,
    mul_one,mul_zero,zero_add] at he₀ he₁
  rw [he₀,add_zero] at he₁
  apply M.nonsingular
  rw [he₀,he₁,mul_zero,mul_zero,sub_zero]

theorem ext_regular (p q : ℚ[X])
    (h : ∀ x y, M.At x y → p.eval x = q.eval x) : p = q := by
  by_contra he
  obtain ⟨x,hx,hd⟩ := ((eventually_cofinite_not_isRoot (sub_ne_zero.mpr he)).and
    (eventually_cofinite_not_isRoot M.den_ne)).exists
  have hxy : M.At x (M.num.eval x / M.den.eval x) :=
    ⟨hd, (div_mul_cancel₀ _ (show M.den.eval x ≠ 0 from hd)).symm⟩
  exact hx (by rw [IsRoot,eval_sub,sub_eq_zero]; exact h _ _ hxy)

def adj : Mobius where
  a := M.d
  b := -M.b
  c := -M.c
  d := M.a
  nonsingular := by
    rw [neg_mul_neg,mul_comm M.d]
    exact M.nonsingular

theorem adj_at {x y : ℚ} (h : M.At x y) :
    M.adj.At y x ∧ M.adj.den.eval y * M.den.eval x = M.a*M.d - M.b*M.c := by
  have he := h.2
  simp only [num,den,eval_add,eval_mul,eval_C,eval_X] at he
  have e : M.adj.den.eval y * M.den.eval x = M.a*M.d - M.b*M.c := by
    simp only [adj,den,eval_add,eval_mul,eval_C,eval_X]
    linear_combination M.c * he
  refine ⟨⟨left_ne_zero_of_mul (e.symm ▸ M.nonsingular),?_⟩,e⟩
  simp only [adj,den,num,eval_add,eval_mul,eval_C,eval_X]
  linear_combination -he

def transform (n : ℕ) (F : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ F.support, C (F.coeff j) * M.num^j * M.den^(n-j)

theorem degree_transform {F : ℚ[X]} {n : ℕ} (hd : F.natDegree ≤ n) :
    (M.transform n F).natDegree ≤ n := by
  have aux (a b : ℚ) : (C a * X + C b).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X])
    · rw [natDegree_C]; decide
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  have hl := (le_natDegree_of_mem_supp i hi).trans hd
  have hu : (M.num^i).natDegree ≤ i := by
    rw [natDegree_pow]
    simpa only [Nat.mul_one,num] using Nat.mul_le_mul_left i (aux M.a M.b)
  have hv : (M.den^(n-i)).natDegree ≤ n-i := by
    rw [natDegree_pow]
    simpa only [Nat.mul_one,den] using Nat.mul_le_mul_left (n-i) (aux M.c M.d)
  exact natDegree_mul_le.trans ((Nat.add_le_add ((natDegree_C_mul_le ..).trans hu) hv).trans
    (by omega))

theorem eval_transform {F : ℚ[X]} {n : ℕ} (hd : F.natDegree ≤ n)
    {x y : ℚ} (h : M.At x y) :
    (M.transform n F).eval x = F.eval y * M.den.eval x ^ n := by
  rw [transform,eval_finsetSum,eval_eq_sum (p := F) (x := y),Polynomial.sum_def,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hl := (le_natDegree_of_mem_supp i hi).trans hd
  have hm : M.den.eval x^i * M.den.eval x^(n-i) = M.den.eval x^n := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,h.2,mul_pow,mul_assoc,mul_assoc,hm,
    mul_assoc]

theorem adj_transform {F : ℚ[X]} {n : ℕ} (hd : F.natDegree ≤ n) :
    M.adj.transform n (M.transform n F) = C ((M.a*M.d-M.b*M.c)^n)*F := by
  apply M.adj.ext_regular
  intro x y h
  have e := M.adj.adj_at h
  have he : M.adj.adj = M := by simp [adj]
  rw [he] at e
  rw [M.adj.eval_transform (M.degree_transform hd) h, M.eval_transform hd e.1,
    mul_assoc, ← mul_pow, e.2, eval_mul,eval_C]
  simp only [adj,neg_mul_neg,mul_comm]

theorem transform_square (A B : ℚ[X]) (k n : ℕ)
    (ha : A.natDegree ≤ k) (hb : B.natDegree+2*k ≤ n) :
    M.transform n (A^2*B) = (M.transform k A)^2 * M.transform (n-2*k) B := by
  have hab : (A^2*B).natDegree ≤ n := natDegree_mul_le.trans (by rw [natDegree_pow]; omega)
  apply M.ext_regular
  intro x y h
  have he : M.den.eval x^n = (M.den.eval x^k)^2 * M.den.eval x^(n-2*k) := by
    rw [← pow_mul,← pow_add,show k*2+(n-2*k)=n by omega]
  rw [M.eval_transform hab h,eval_mul,eval_pow,eval_mul,eval_pow,M.eval_transform ha h,
    M.eval_transform (show B.natDegree ≤ n-2*k by omega) h, he]
  ring

end Mobius
end BeyondBox.TwistRank
