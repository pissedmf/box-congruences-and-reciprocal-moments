module

public import BeyondBox.RadicalBound.Model
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Absolute heights and the growth of integral binary forms
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real

namespace Pair

theorem abs_cast (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

def height (x : Pair) : ℝ := max |(x.a : ℝ)| |(x.b : ℝ)|

theorem one_le_height (x : Pair) (hx : IsCoprime x.a x.b) : 1 ≤ x.height := by
  unfold height
  by_cases ha : x.a = 0
  · have hb : x.b ≠ 0 := by
      intro hb
      obtain ⟨c, d, h⟩ := hx
      simp [ha, hb] at h
    apply le_max_of_le_right
    rw [← abs_cast]
    exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr hb)
  apply le_max_of_le_left
  rw [← abs_cast]
  exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr ha)

variable {n : ℕ}

/-- An integral binary form given by its coefficients, in increasing
order of the exponent of the first coordinate. -/
def value (c : Fin (n + 1) → ℤ) (x : Pair) : ℤ :=
  ∑ i, c i * (x.a ^ (i : ℕ) * x.b ^ (n - (i : ℕ)))

theorem abs_value (c : Fin (n + 1) → ℤ) (x : Pair) :
    ((value c x).natAbs : ℝ) ≤ (∑ i, |(c i : ℝ)|) * x.height ^ n := by
  have ha : |(x.a : ℝ)| ≤ x.height := le_max_left _ _
  have hb : |(x.b : ℝ)| ≤ x.height := le_max_right _ _
  rw [abs_cast, value, Int.cast_sum, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  simp only [Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ x.height ^ (i : ℕ) * x.height ^ (n - (i : ℕ)) := by
      have h₀ := (abs_nonneg _).trans ha
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _)
        (pow_le_pow_left₀ (abs_nonneg _) hb _) (by positivity) (pow_nonneg h₀ _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

/-- The polynomial growth input for either an affine specialization
`(a,1)` or a primitive binary pair. -/
def growth {A : Type*} (rep : A → Pair) (c : Fin (n + 1) → ℤ)
    (hprim : ∀ x, IsCoprime (rep x).a (rep x).b) (hnz : ∀ x, value c (rep x) ≠ 0) :
    Growth (fun x => (rep x).height) (fun x => (value c (rep x)).natAbs) n where
  one_le x := one_le_height _ (hprim x)
  pos x := Int.natAbs_pos.mpr (hnz x)
  cost := log (max 1 (∑ i, |(c i : ℝ)|))
  nonneg := log_nonneg (le_max_left _ _)
  upper x := by
    let C := max 1 (∑ i, |(c i : ℝ)|)
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ht : 0 < (rep x).height := lt_of_lt_of_le zero_lt_one (one_le_height _ (hprim x))
    have h₀ : 0 < ((value c (rep x)).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (hnz x)
    have h := log_le_log h₀ ((abs_value c (rep x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg ht.le _)))
    rw [log_mul hc.ne' (pow_pos ht n).ne', log_pow, add_comm] at h
    exact h

def affine (a : ℤ) : Pair := ⟨a, 1⟩

theorem height_affine (a : ℤ) : (affine a).height = max 1 |(a : ℝ)| := by
  simp [affine, height, max_comm]

theorem value_affine (c : Fin (n + 1) → ℤ) (a : ℤ) :
    value c (affine a) = ∑ i, c i * a ^ (i : ℕ) := by
  simp [affine, value]

/-- Both the binary and affine conventions allow padding the polynomial
by zero coefficients up to the chosen degree. -/
def coefficients (n : ℕ) (f : Polynomial ℤ) (i : Fin (n + 1)) := f.coeff i

theorem eval_affine {f : Polynomial ℤ} (hf : f.natDegree ≤ n) (a : ℤ) :
    value (coefficients n f) (affine a) = f.eval a := by
  simp only [value_affine, coefficients, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf),
    ← Fin.sum_univ_eq_sum_range]

theorem eval_binary {f : Polynomial ℤ} (hf : f.natDegree ≤ n) (x : Pair) (hb : x.b ≠ 0) :
    (value (coefficients n f) x : ℚ) =
      (x.b : ℚ) ^ n * f.eval₂ (Int.castRingHom ℚ) x.slope := by
  rw [value, Int.cast_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hf),
    ← Fin.sum_univ_eq_sum_range, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [coefficients, Int.cast_mul, Int.cast_pow, Int.coe_castRingHom, slope, div_pow]
  have hb' : (x.b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hpow : (x.b : ℚ) ^ n = (x.b : ℚ) ^ (i : ℕ) * (x.b : ℚ) ^ (n - (i : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
  rw [hpow]
  field_simp

end Pair

end BeyondBox.RadicalBound
