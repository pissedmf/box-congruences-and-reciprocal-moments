module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# A fixed-width envelope for real polynomial sublevel sets
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {p : ℝ[X]} {n : ℕ}

theorem leading_bound (hd : p.natDegree = n+1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : ℝ, |x| ≤ R →
      |p.eval x - p.leadingCoeff*x^(n+1)| ≤ |p.leadingCoeff| * K*R^n := by
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  let L := ∑ i ∈ range p.natDegree, |p.coeff i|
  have ha := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  let K := max 1 (L/|p.leadingCoeff|)
  have hk : L ≤ |p.leadingCoeff| * K := by
    rw [mul_comm, ← div_le_iff₀ ha]
    exact le_max_right _ _
  refine ⟨K,le_max_left _ _,fun R hR x hx ↦ ?_⟩
  have hr := zero_le_one.trans hR
  rw [eval_eq_sum_range, sum_range_succ, coeff_natDegree, ← hd, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [hd]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (pow_nonneg hr n))
  unfold L
  rw [hd, sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (abs_nonneg x) hx i).trans
      (pow_le_pow_right₀ hR (Nat.le_of_lt_succ (mem_range.mp hi)))) (abs_nonneg _)

def realRadius (p : ℝ[X]) := |p.leadingCoeff|⁻¹ ^ (1 / (p.natDegree : ℝ))

theorem realRadius_pos (hp : p ≠ 0) : 0 < realRadius p :=
  Real.rpow_pos_of_pos (inv_pos.mpr (abs_pos.mpr (leadingCoeff_ne_zero.mpr hp))) _

theorem realRadius_eq (hp : p ≠ 0) (hd : 0 < p.natDegree) (U : ℝ) :
    |p.leadingCoeff| * (realRadius p * U)^p.natDegree = U^p.natDegree := by
  have ha := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  have hd' : (p.natDegree:ℝ) ≠ 0 := by positivity
  rw [mul_pow, realRadius, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hd',
    Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- No monotonicity assumption is needed on the outer rays. -/
theorem sublevel_sandwich (hd : p.natDegree = n+1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ U : ℝ, 0 < U → ∀ x : ℝ,
      (|p.eval x| ≤ U^p.natDegree → |x| ≤ realRadius p * U + K) ∧
      (|x| ≤ realRadius p * U - K → |p.eval x| ≤ U^p.natDegree) := by
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  have ha := abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)
  obtain ⟨K,hK,h⟩ := leading_bound hd
  refine ⟨K,hK,fun U hU x ↦ ?_⟩
  let R := realRadius p * U
  have hr : 0 < R := mul_pos (realRadius_pos hp) hU
  have hu : U^p.natDegree = |p.leadingCoeff| * R^n * R := by
    rw [← realRadius_eq hp (show 0 < p.natDegree by omega), hd, pow_succ, mul_assoc]
  rw [hu]
  have he : |p.leadingCoeff*x^(n+1)| = |p.leadingCoeff| * |x|^n * |x| := by
    rw [abs_mul, abs_pow, pow_succ, mul_assoc]
  constructor
  · intro hf
    by_contra! hx
    have h₁ : 1 ≤ |x| := by linarith
    have h₂ : R ≤ |x| := by linarith
    have hl := abs_sub_le (p.leadingCoeff*x^(n+1)) (p.eval x) 0
    rw [sub_zero, sub_zero, abs_sub_comm (p.leadingCoeff*x^(n+1)), he] at hl
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h₂ n) ha.le) hr.le
    have hy := mul_lt_mul_of_pos_left hx (show 0 < |p.leadingCoeff| * |x|^n by
      exact mul_pos ha (pow_pos (zero_lt_one.trans_le h₁) _))
    linarith only [hl, hh, hy, h _ h₁ x le_rfl, hf]
  · intro hx
    have h₁ : 1 ≤ R := by linarith [abs_nonneg x]
    have h₂ : |x| ≤ R := by linarith
    have hl := abs_sub_le (p.eval x) (p.leadingCoeff*x^(n+1)) 0
    rw [sub_zero, sub_zero, he] at hl
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) h₂ n) ha.le) (abs_nonneg x)
    have hy := mul_le_mul_of_nonneg_left hx (mul_nonneg ha.le (pow_nonneg hr.le n))
    linarith only [hl,hh,hy,h _ h₁ x h₂]

end BeyondBox.GranvilleCount
