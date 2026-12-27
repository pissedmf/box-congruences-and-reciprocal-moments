module

public import BeyondBox.MarkedComparison.Probability

/-!
# A finite coupling preserving every observable determined by a common record
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {α β : Type*} [Fintype α] [Fintype β]

def residual (μ ν : α → ℝ) (K : α → β → ℝ) (a : α) := μ a - ∑ a', joint μ ν K a a'

def coupling (μ ν : α → ℝ) (K : α → β → ℝ) (a a' : α) : ℝ :=
  joint μ ν K a a' + residual μ ν K a * residual ν μ K a' / (1 - ∑ b, common μ ν K b)

theorem residual_mass {μ ν : α → ℝ} {K : α → β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hν : ∀ a, 0 ≤ ν a) (hK : ∀ a b, 0 ≤ K a b) (hμ' : ∑ a, μ a = 1) :
    ∑ a, residual μ ν K a = 1 - ∑ b, common μ ν K b := by
  simp only [residual, sum_sub_distrib, hμ', joint_total hμ hν hK]

theorem residual_nonneg {μ ν : α → ℝ} {K : α → β → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (hK : ∀ a b, 0 ≤ K a b) (hK' : ∀ a, ∑ b, K a b = 1) (a : α) :
    0 ≤ residual μ ν K a := sub_nonneg.mpr (joint_le hμ hK hK' a)

theorem coupling_comm (μ ν : α → ℝ) (K : α → β → ℝ) (a a' : α) :
    coupling μ ν K a a' = coupling ν μ K a' a := by
  unfold coupling
  rw [joint_comm, mul_comm]
  have he : common μ ν K = common ν μ K := funext fun _ => min_comm _ _
  rw [he]

theorem coupling_rows {μ ν : α → ℝ} {K : α → β → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ' : ∑ a, μ a = 1) (hν' : ∑ a, ν a = 1)
    (hK : ∀ a b, 0 ≤ K a b) (hK' : ∀ a, ∑ b, K a b = 1) (a : α) :
    ∑ a', coupling μ ν K a a' = μ a := by
  unfold coupling
  have he : common ν μ K = common μ ν K := funext fun _ => min_comm _ _
  rw [sum_add_distrib, ← sum_div, ← mul_sum, residual_mass hν hμ hK hν', he]
  by_cases h : 1 - ∑ b, common μ ν K b = 0
  · have hz : residual μ ν K a = 0 := (sum_eq_zero_iff_of_nonneg
      (fun i _ => residual_nonneg (ν := ν) hμ hK hK' i)).mp
        ((residual_mass hμ hν hK hμ').trans h) a (mem_univ _)
    rw [h, div_zero, add_zero]
    exact (sub_eq_zero.mp hz).symm
  · rw [mul_div_cancel_right₀ _ h, residual, add_sub_cancel]

theorem joint_le_coupling {μ ν : α → ℝ} {K : α → β → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a) (hμ' : ∑ a, μ a = 1)
    (hK : ∀ a b, 0 ≤ K a b) (hK' : ∀ a, ∑ b, K a b = 1) (a a' : α) :
    joint μ ν K a a' ≤ coupling μ ν K a a' := by
  have h : 0 ≤ 1 - ∑ b, common μ ν K b := by
    rw [← residual_mass hμ hν hK hμ']
    exact sum_nonneg fun i _ => residual_nonneg hμ hK hK' i
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg
    (residual_nonneg hμ hK hK' a) (residual_nonneg hν hK hK' a')) h)

theorem coupling_failure {μ ν : α → ℝ} {K : α → β → ℝ} {R : α → α → Prop}
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ' : ∑ a, μ a = 1) (hν' : ∑ a, ν a = 1)
    (hK : ∀ a b, 0 ≤ K a b) (hK' : ∀ a, ∑ b, K a b = 1)
    (hR : ∀ a a' b, 0 < K a b → 0 < K a' b → R a a') :
    ∑ a, ∑ a', (if R a a' then 0 else coupling μ ν K a a') ≤
      1/2 * ∑ b, |∑ a, (μ a - ν a) * K a b| := by
  rw [← overlap hμ' hν' hK', ← joint_total hμ hν hK]
  calc
    _ ≤ ∑ a, ∑ a', (coupling μ ν K a a' - joint μ ν K a a') := by
      refine sum_le_sum fun a _ => sum_le_sum fun a' _ => ?_
      split_ifs with hr
      · exact sub_nonneg.mpr (joint_le_coupling hμ hν hμ' hK hK' a a')
      · have he : joint μ ν K a a' = 0 := by
          refine sum_eq_zero fun b _ => ?_
          by_cases ha : 0 < K a b
          · have hz := (hK a' b).antisymm (le_of_not_gt (fun hb => hr (hR a a' b ha hb)))
            simp [conditional, ← hz]
          · have hz := (hK a b).antisymm (le_of_not_gt ha)
            simp [conditional, ← hz]
        rw [he, sub_zero]
    _ = _ := by
      simp only [sum_sub_distrib, coupling_rows hμ hν hμ' hν' hK hK', hμ']

end BeyondBox.MarkedComparison
