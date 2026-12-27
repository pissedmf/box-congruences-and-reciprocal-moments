module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Overlap coupling of finite record laws
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {α β : Type*} [Fintype α] [Fintype β]

def push (μ : α → ℝ) (K : α → β → ℝ) (b : β) : ℝ := ∑ a, μ a * K a b

def common (μ ν : α → ℝ) (K : α → β → ℝ) (b : β) : ℝ :=
  min (push μ K b) (push ν K b)

theorem push_sum (μ : α → ℝ) {K : α → β → ℝ} (hK : ∀ a, ∑ b, K a b = 1) :
    ∑ b, push μ K b = ∑ a, μ a := by
  unfold push
  rw [sum_comm]
  simp only [← mul_sum, hK, mul_one]

theorem overlap {μ ν : α → ℝ} {K : α → β → ℝ} (hμ : ∑ a, μ a = 1)
    (hν : ∑ a, ν a = 1) (hK : ∀ a, ∑ b, K a b = 1) :
    1 - ∑ b, common μ ν K b = 1/2 * ∑ b, |∑ a, (μ a - ν a) * K a b| := by
  have e (b : β) : |∑ a, (μ a - ν a) * K a b| =
      push μ K b + push ν K b - 2 * common μ ν K b := by
    simp only [sub_mul, sum_sub_distrib]
    change |push μ K b - push ν K b| = _
    unfold common
    rcases le_total (push μ K b) (push ν K b) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, push_sum μ hK, push_sum ν hK, hμ, hν]
  ring

def conditional (μ : α → ℝ) (K : α → β → ℝ) (b : β) (a : α) :=
  μ a * K a b / push μ K b

def joint (μ ν : α → ℝ) (K : α → β → ℝ) (a a' : α) :=
  ∑ b, common μ ν K b * conditional μ K b a * conditional ν K b a'

omit [Fintype β] in
theorem push_nonneg {μ : α → ℝ} {K : α → β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hK : ∀ a b, 0 ≤ K a b) (b : β) : 0 ≤ push μ K b :=
  sum_nonneg fun a _ => mul_nonneg (hμ a) (hK a b)

theorem joint_nonneg {μ ν : α → ℝ} {K : α → β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hν : ∀ a, 0 ≤ ν a) (hK : ∀ a b, 0 ≤ K a b) (a a' : α) : 0 ≤ joint μ ν K a a' :=
  sum_nonneg fun b _ => mul_nonneg (mul_nonneg
    (le_min (push_nonneg hμ hK b) (push_nonneg hν hK b))
    (div_nonneg (mul_nonneg (hμ a) (hK a b)) (push_nonneg hμ hK b)))
    (div_nonneg (mul_nonneg (hν a') (hK a' b)) (push_nonneg hν hK b))

omit [Fintype β] in
theorem conditional_sum {μ : α → ℝ} {K : α → β → ℝ} {b : β}
    (h : push μ K b ≠ 0) : ∑ a, conditional μ K b a = 1 := by
  simp only [conditional, ← sum_div]
  exact div_self h

theorem joint_comm (μ ν : α → ℝ) (K : α → β → ℝ) (a a' : α) :
    joint μ ν K a a' = joint ν μ K a' a := by
  unfold joint
  refine sum_congr rfl fun b _ => ?_
  rw [common, common, min_comm]
  ring

theorem joint_rows {μ ν : α → ℝ} {K : α → β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hK : ∀ a b, 0 ≤ K a b) (a : α) :
    ∑ a', joint μ ν K a a' = ∑ b, common μ ν K b * conditional μ K b a := by
  unfold joint
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum]
  by_cases h : push ν K b = 0
  · simp [common, h, min_eq_right (push_nonneg hμ hK b)]
  · rw [conditional_sum h, mul_one]

theorem joint_le {μ ν : α → ℝ} {K : α → β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hK : ∀ a b, 0 ≤ K a b) (hK' : ∀ a, ∑ b, K a b = 1) (a : α) :
    ∑ a', joint μ ν K a a' ≤ μ a := by
  rw [joint_rows hμ hK]
  calc
    _ ≤ ∑ b, μ a * K a b := by
      refine sum_le_sum fun b _ => ?_
      unfold conditional
      rcases (push_nonneg hμ hK b).eq_or_lt with h | h
      · simp only [← h, div_zero, mul_zero]
        exact mul_nonneg (hμ a) (hK a b)
      · rw [← mul_div_assoc, div_le_iff₀ h, mul_comm _ (push μ K b)]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg (hμ a) (hK a b))
    _ = μ a := by rw [← mul_sum, hK', mul_one]

theorem joint_total {μ ν : α → ℝ} {K : α → β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hν : ∀ a, 0 ≤ ν a) (hK : ∀ a b, 0 ≤ K a b) :
    ∑ a, ∑ a', joint μ ν K a a' = ∑ b, common μ ν K b := by
  simp_rw [joint_rows hμ hK]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum]
  by_cases h : push μ K b = 0
  · simp [common, h, min_eq_left (push_nonneg hν hK b)]
  · rw [conditional_sum h, mul_one]

end BeyondBox.MarkedComparison
