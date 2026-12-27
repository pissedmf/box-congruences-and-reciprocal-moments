module

public import BeyondBox.GranvilleCount.Representatives
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Homogenization and congruence-compatible coordinates
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

def form {R : Type*} [CommRing R] (f : ℤ[X]) (n : ℕ) (x y : R) : R :=
  ∑ i ∈ range (f.natDegree + 1), (f.coeff i : R) * x^i * y^(n-i)

def formZ (f : ℤ[X]) (n : ℕ) (v : Vector) := form f n v.1 v.2

variable {f : ℤ[X]} {n : ℕ}

theorem form_homogeneous {R : Type*} [CommRing R] (hd : f.natDegree ≤ n) (t x y : R) :
    form f n (t*x) (t*y) = t^n * form f n x y := by
  rw [form, form, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have he := Nat.add_sub_of_le ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hd)
  rw [mul_pow, mul_pow]
  conv => rhs; lhs; rw [← he, pow_add]
  ring

theorem form_neg (hd : f.natDegree ≤ n) (hn : Even n) (x : Vector) :
    formZ f n (-x) = formZ f n x := by
  simpa [formZ, hn.neg_pow] using form_homogeneous hd (-1 : ℤ) x.1 x.2

theorem form_infinity (hd : f.natDegree ≤ n) : form f n (1:ℤ) 0 = f.coeff n := by
  by_cases h : n = f.natDegree
  · rw [form, sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · simp
    intro i hi hn
    have := mem_range.mp hi
    simp [zero_pow (show n - i ≠ 0 by omega)]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    simp [zero_pow (show n - i ≠ 0 by omega)]

theorem form_rep (hd : f.natDegree ≤ n) (x : Option ℚ) :
    formZ f n (rep x) = binary f n x := by
  cases x with
  | none => exact form_infinity hd
  | some x => simp [formZ, rep, form, binary]

theorem form_signed (hd : f.natDegree ≤ n) (hn : Even n) (x : Option ℚ) (b : Bool) :
    formZ f n (signed x b) = binary f n x := by
  cases b <;> simp [signed, form_neg hd hn, form_rep hd]

theorem form_cast {R : Type*} [CommRing R] (f : ℤ[X]) (n : ℕ) (v : Vector) :
    ((formZ f n v : ℤ) : R) = form f n (v.1 : R) (v.2 : R) := by
  simp only [formZ, form, Int.cast_id, Int.cast_sum, Int.cast_mul, Int.cast_pow]

theorem form_congr (f : ℤ[X]) (n q : ℕ) {v w : Vector} (he : reduce q v = reduce q w) :
    formZ f n v ≡ formZ f n w [ZMOD q] := by
  rw [← ZMod.intCast_eq_intCast_iff, form_cast, form_cast]
  exact congrArg₂ (form f n) (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem eval_congr (f : ℤ[X]) (q : ℕ) {x y : ℤ} (he : (x:ZMod q) = y) :
    f.eval x ≡ f.eval y [ZMOD q] := by
  rw [← ZMod.intCast_eq_intCast_iff, eval_eq_sum_range, eval_eq_sum_range]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, he]

theorem form_chart {R : Type*} [Field R] (hd : f.natDegree ≤ n) (x y : R) (hy : y ≠ 0) :
    form f n x y = y^n * form f n (x/y) 1 := by
  simpa only [mul_div_cancel₀ _ hy, mul_one] using form_homogeneous hd y (x/y) 1

theorem form_reverse_chart {R : Type*} [Field R] (hd : f.natDegree ≤ n)
    (x y : R) (hx : x ≠ 0) :
    form f n x y = x^n * form f n 1 (y/x) := by
  simpa only [mul_div_cancel₀ _ hx, mul_one] using form_homogeneous hd x 1 (y/x)

end BeyondBox.GranvilleCount
