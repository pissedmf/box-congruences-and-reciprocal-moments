module

public import BeyondBox.GranvilleTwists.Binary
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Substitution of a fractional linear change into a binary form
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {p : ℚ[X]} {n : ℕ}

theorem homogeneous_sum (h : p.natDegree ≤ n) (u v : ℚ) :
    homogeneous p n u v = ∑ i ∈ range (n+1), p.coeff i * (u^i*v^(n-i)) := by
  by_cases hv : v = 0
  · rw [homogeneous,ite_eq_left hv,sum_eq_single_of_mem n (by simp)]
    · simp
    intro i hi hne
    have hi' := mem_range.mp hi
    rw [hv,zero_pow (show n-i ≠ 0 by omega),mul_zero,mul_zero]
  rw [homogeneous,ite_eq_right hv,eval_eq_sum_range' (Nat.lt_succ_of_le h),sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hp : v^n/v^i = v^(n-i) := by
    rw [div_eq_iff (pow_ne_zero i hv),← pow_add,Nat.sub_add_cancel hi']
  rw [div_pow,mul_assoc,div_mul_eq_mul_div,mul_div_assoc,hp]

theorem homogeneous_scale (h : p.natDegree ≤ n) (u v t : ℚ) :
    homogeneous p n (u*t) (v*t) = homogeneous p n u v * t^n := by
  rw [homogeneous_sum h,homogeneous_sum h,sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_pow,mul_pow,mul_mul_mul_comm (u^i),← pow_add,Nat.add_sub_of_le hi']
  ring

def linear (a b : ℚ) := C a * X + C b

theorem deg_linear (a b : ℚ) : (linear a b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
  · simp

theorem deg_linear_pow (a b : ℚ) (i : ℕ) : ((linear a b)^i).natDegree ≤ i := by
  simpa using natDegree_pow_le_of_le i (deg_linear a b)

theorem leading_linear (a b : ℚ) (i : ℕ) : ((linear a b)^i).coeff i = a^i := by
  simpa [linear] using coeff_pow_of_natDegree_le (m := i) (deg_linear a b)

/-- The polynomial in the affine parameter after substitution, including
the denominator factor. -/
def chart (p : ℚ[X]) (n : ℕ) (M : Mobius) :=
  ∑ i ∈ range (n+1), C (p.coeff i) * ((linear M.a M.b)^i * (linear M.c M.d)^(n-i))

theorem degree_chart (p : ℚ[X]) (n : ℕ) (M : Mobius) : (chart p n M).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro i hi
  refine (natDegree_C_mul_le _ _).trans ?_
  have hii := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (natDegree_mul_le_of_le (deg_linear_pow _ _ i) (deg_linear_pow _ _ (n-i))).trans
    (Nat.add_sub_of_le hii).le

theorem chart_coeff (h : p.natDegree ≤ n) (M : Mobius) :
    (chart p n M).coeff n = homogeneous p n M.a M.c := by
  rw [chart,finsetSum_coeff,homogeneous_sum h]
  refine sum_congr rfl ?_
  intro i hi
  have he := coeff_mul_add_eq_of_natDegree_le (deg_linear_pow M.a M.b i)
    (deg_linear_pow M.c M.d (n-i))
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),leading_linear,
    leading_linear] at he
  rw [coeff_C_mul,he]

theorem chart_eval (h : p.natDegree ≤ n) (M : Mobius) (x : ℚ) :
    (chart p n M).eval x = homogeneous p n (M.first x 1) (M.second x 1) := by
  rw [chart,eval_finsetSum,homogeneous_sum h]
  simp only [linear,eval_mul,eval_add,eval_pow,eval_C,eval_X,Mobius.first,Mobius.second,mul_one]

theorem chart_pullback (h : p.natDegree ≤ n) (M : Mobius) (u v : ℚ) :
    homogeneous p n (M.first u v) (M.second u v) =
      homogeneous (chart p n M) n u v := by
  by_cases hv : v = 0
  · subst v
    simp only [Mobius.first,Mobius.second,mul_zero,add_zero,homogeneous_scale h]
    rw [← chart_coeff h M]
    simp [homogeneous]
  have hx : M.first u v = M.first (u/v) 1 * v := by
    unfold Mobius.first
    field_simp
  have hy : M.second u v = M.second (u/v) 1 * v := by
    unfold Mobius.second
    field_simp
  rw [hx,hy,homogeneous_scale h,← chart_eval h]
  simp only [homogeneous,ite_eq_right hv]

end BeyondBox.GranvilleTwists
