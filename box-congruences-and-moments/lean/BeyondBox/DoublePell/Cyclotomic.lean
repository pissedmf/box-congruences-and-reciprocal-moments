module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Tactic.LinearCombination

/-!
# Homogeneous cyclotomic factors with either sign of the conjugate
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.DoublePell

variable {x y : ℝ} {n : ℕ}

/-- Homogeneous evaluation in two real variables. -/
def cyc (x y : ℝ) (n : ℕ) : ℝ :=
  (cyclotomic n ℝ).eval (x/y) * y ^ n.totient

/-- Omit the linear factor so that symmetry is exact. -/
def symCyc (x y : ℝ) (n : ℕ) : ℝ := if n = 1 then 1 else cyc x y n

theorem cyc_prod (hy : y ≠ 0) (hn : 0 < n) :
    ∏ i ∈ n.divisors, cyc x y i = x^n - y^n := by
  unfold cyc
  rw [prod_mul_distrib, ← Polynomial.eval_prod,
    prod_cyclotomic_eq_X_pow_sub_one hn, Finset.prod_pow_eq_pow_sum,
    Nat.sum_totient, eval_sub,eval_pow,eval_X,eval_one,div_pow]
  field_simp

theorem symCyc_prod (hy : y ≠ 0) (hn : 0 < n) :
    (∏ i ∈ n.divisors, symCyc x y i) * (x-y) = x^n - y^n := by
  have h1 := Nat.one_mem_divisors.mpr hn.ne'
  have he : ∏ i ∈ n.divisors.erase 1, symCyc x y i =
      ∏ i ∈ n.divisors.erase 1, cyc x y i := by
    exact prod_congr rfl (fun i hi => ite_eq_right (mem_erase.mp hi).1)
  rw [← cyc_prod hy hn,← prod_erase_mul _ _ h1,← prod_erase_mul _ (cyc x y) h1,he]
  have hc : cyc x y 1 = x-y := by
    simp [cyc]
    field_simp
  rw [show symCyc x y 1 = 1 by simp [symCyc],mul_one,hc]

theorem real_pow_dom (hxy : |y| < x) (hn : 0 < n) : y^n < x^n := by
  apply (le_abs_self _).trans_lt
  rw [abs_pow]
  exact pow_lt_pow_left₀ hxy (abs_nonneg _) hn.ne'

/-- Symmetry by cancellation over proper divisors, without an integrality assumption. -/
theorem symCyc_swap (hy : y ≠ 0) (hxy : |y| < x) (hn : 0 < n) :
    symCyc x y n = symCyc y x n := by
  have hx : x ≠ 0 := ((abs_nonneg _).trans_lt hxy).ne'
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hp := symCyc_prod (x := x) hy hn
    have hq := symCyc_prod (x := y) hx hn
    have hnz : (∏ i ∈ n.divisors, symCyc x y i) * (x-y) ≠ 0 :=
      hp.trans_ne (sub_pos.mpr (real_pow_dom hxy hn)).ne'
    have he : (∏ i ∈ n.divisors, symCyc x y i) * (x-y) =
        (∏ i ∈ n.divisors, symCyc y x i) * (x-y) := by
      rw [hp]
      linear_combination hq
    have hf : ∏ i ∈ n.properDivisors, symCyc x y i =
        ∏ i ∈ n.properDivisors, symCyc y x i := by
      apply prod_congr rfl
      intro i hi
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hi
      exact ih i hl (Nat.pos_of_dvd_of_pos hd hn)
    rw [← Nat.cons_self_properDivisors hn.ne',prod_cons,mul_assoc] at hnz
    rw [← Nat.cons_self_properDivisors hn.ne',prod_cons,prod_cons,mul_assoc,mul_assoc,
      ← hf] at he
    exact mul_right_cancel₀ (mul_ne_zero_iff.mp hnz).2 he

/-- The triangle inequality at every primitive root handles negative ratios as well. -/
theorem cyc_abs (hy : y ≠ 0) (hn : 0 < n) :
    |cyc x y n| ≤ (|x|+|y|)^n.totient := by
  have he : |(cyclotomic n ℝ).eval (x/y)| ≤ (|x/y|+1)^n.totient := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← cyclotomic.eval_apply_ofReal,
      cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne'),
      Polynomial.eval_prod, norm_prod]
    calc
      _ ≤ ∏ _ ∈ primitiveRoots n ℂ, (|x/y| + 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro z hz
        rw [eval_sub,eval_X,eval_C]
        apply (norm_sub_le _ _).trans
        rw [Complex.norm_real,Real.norm_eq_abs,
          ((mem_primitiveRoots hn).mp hz).norm'_eq_one hn.ne']
      _ = _ := by rw [prod_const,Complex.card_primitiveRoots]
  rw [cyc,abs_mul,abs_pow]
  apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ |y| ^ n.totient)).trans_eq
  rw [← mul_pow,add_mul,abs_div,div_mul_cancel₀ _ (abs_ne_zero.mpr hy),one_mul]

end BeyondBox.DoublePell
