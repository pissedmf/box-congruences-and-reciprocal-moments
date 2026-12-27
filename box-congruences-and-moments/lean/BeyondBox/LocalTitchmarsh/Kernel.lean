module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Success records and the disclosed failures of the localised Titchmarsh observation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Sum of the absolute discrepancies at the output of a finite kernel. -/
def recordNorm (K : α → β → ℝ) (μ ν : α → ℝ) : ℝ :=
  ∑ b, |∑ a, (μ a - ν a) * K a b|

/-- A kernel supported on successes. A zero row means that no prime can be selected. -/
structure Success (K : α → β → ℝ) (F : Finset α) : Prop where
  nonneg : ∀ a b, 0 ≤ K a b
  row : ∀ a, ∑ b, K a b = if a ∈ F then 0 else 1

/-- On failure the record reveals the whole tuple. These outputs are disjoint from successes. -/
def fullRecord (K : α → β → ℝ) (F : Finset α) (a : α) : β ⊕ α → ℝ
  | .inl b => K a b
  | .inr i => if a = i then (if a ∈ F then 1 else 0) else 0

variable {K : α → β → ℝ} {F : Finset α} {μ ν : α → ℝ}

omit [Fintype α] in
theorem Success.full_nonneg (h : Success K F) (a : α) (c : β ⊕ α) :
    0 ≤ fullRecord K F a c := by
  cases c with
  | inl b => exact h.nonneg a b
  | inr i => simp only [fullRecord]; split_ifs <;> simp

theorem Success.full_row (h : Success K F) (a : α) :
    ∑ c, fullRecord K F a c = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [fullRecord, h.row, Fintype.sum_ite_eq]
  split <;> simp

theorem recordNorm_nonneg (K : α → β → ℝ) (μ ν : α → ℝ) :
    0 ≤ recordNorm K μ ν :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem recordNorm_total (K : α → β → ℝ) (μ ν : α → ℝ) :
    |∑ a, (μ a - ν a) * (∑ b, K a b)| ≤ recordNorm K μ ν := by
  simp only [mul_sum]
  rw [sum_comm]
  exact abs_sum_le_sum_abs _ _

theorem Success.mass_complement (h : Success K F) (μ ν : α → ℝ) :
    |∑ a ∈ univ \ F, (μ a - ν a)| ≤ recordNorm K μ ν := by
  have he : univ \ F = univ.filter (fun a => a ∉ F) := by ext; simp
  rw [he, sum_filter]
  simpa only [h.row, mul_ite, mul_one, mul_zero, ite_not] using recordNorm_total K μ ν

/-- Exact norm splitting with the overlap retained, including degenerate zero masses. -/
theorem fullRecord_norm (K : α → β → ℝ) (F : Finset α) (μ ν : α → ℝ) :
    recordNorm (fullRecord K F) μ ν =
    recordNorm K μ ν + (∑ a ∈ F, μ a) + (∑ a ∈ F, ν a) -
      2 * ∑ a ∈ F, min (μ a) (ν a) := by
  have hi (i : α) :
      |∑ a, (μ a - ν a) * fullRecord K F a (.inr i)| =
      if i ∈ F then μ i + ν i - 2 * min (μ i) (ν i) else 0 := by
    simp only [fullRecord, mul_ite, mul_zero, mul_one, Fintype.sum_ite_eq']
    by_cases h : i ∈ F
    · rw [ite_eq_left h, ite_eq_left h]
      rcases le_total (μ i) (ν i) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
        ring
    · simp [h]
  unfold recordNorm
  rw [Fintype.sum_sum_type]
  simp only [hi, sum_ite_mem, univ_inter, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp only [fullRecord]
  ring

/-- Constant test on the reserve successes. -/
theorem reserve_mass {D : Finset α} (h : ∀ a, ∑ b, K a b = if a ∈ F \ D then 1 else 0)
    (μ ν : α → ℝ) : |∑ a ∈ F \ D, (μ a - ν a)| ≤ recordNorm K μ ν := by
  simpa only [h, mul_ite, mul_zero, mul_one, sum_ite_mem, univ_inter] using
    recordNorm_total K μ ν

omit [Fintype α] in
/-- A pointwise model-to-prime comparison on ordinary primes, with exceptions charged
to a nonnegative residual mass (for example the higher prime powers). -/
theorem overlap_le (hμ : ∀ a, 0 ≤ μ a) (δ : ℝ) (hδ : 0 ≤ δ) (r : α → ℝ)
    (hr : ∀ a, 0 ≤ r a)
    (h : ∀ a ∈ F, ν a ≤ δ * μ a ∨ μ a ≤ r a) :
    ∑ a ∈ F, min (μ a) (ν a) ≤ δ * ∑ a ∈ F, μ a + ∑ a ∈ F, r a := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rcases h a ha with hm | hm
  · exact (min_le_right _ _).trans (hm.trans (le_add_of_nonneg_right (hr a)))
  · exact (min_le_left _ _).trans (hm.trans (le_add_of_nonneg_left (mul_nonneg hδ (hμ a))))

end BeyondBox.LocalTitchmarsh
