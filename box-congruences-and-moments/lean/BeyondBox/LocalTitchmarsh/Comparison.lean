module

public import BeyondBox.LocalTitchmarsh.Kernel

/-!
# The leading total variation term from two selections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  {μ ν : α → ℝ} {K : α → β → ℝ} {J : α → γ → ℝ}
  {D F : Finset α} {A R E U O M : ℝ}

/-- Double failures and the constant test on reserve successes control the discrepancy on
all failures. The reserve rows outside the prescribed event have total zero. -/
theorem failure_discrepancy (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a) (hD : D ⊆ F)
    (hJ : ∀ a, ∑ b, J a b = if a ∈ F \ D then 1 else 0)
    (hres : recordNorm J μ ν ≤ R) (hexc : ∑ a ∈ D, (μ a + ν a) ≤ E) :
    |(∑ a ∈ F, μ a) - (∑ a ∈ F, ν a)| ≤ R + E := by
  have hD' : |∑ a ∈ D, (μ a - ν a)| ≤ E := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hexc)
    intro a _
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hμ a), abs_of_nonneg (hν a)])
  rw [← sum_sub_distrib, ← sum_sdiff hD]
  exact (abs_add_le _ _).trans (add_le_add ((reserve_mass hJ μ ν).trans hres) hD')

/-- The full comparison at finite scale. Here M is the main contribution of the
model on failures, typically the fair-coin probability times the predicted total mass.
A and R are the primary and reserve costs, E is the double failure cost, U is the error
in the model on failures, and O bounds the common mass on those failures. -/
theorem joint_comparison (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a) (hD : D ⊆ F)
    (hK : Success K F) (hprimary : recordNorm K μ ν ≤ A)
    (hJ : ∀ a, ∑ b, J a b = if a ∈ F \ D then 1 else 0)
    (hres : recordNorm J μ ν ≤ R) (hexc : ∑ a ∈ D, (μ a + ν a) ≤ E)
    (hmodel : |(∑ a ∈ F, ν a) - M| ≤ U)
    (hoverlap : ∑ a ∈ F, min (μ a) (ν a) ≤ O) :
    |(∑ a, μ a) - (∑ a, ν a)| ≤ A + (R + E) ∧
    |recordNorm (fullRecord K F) μ ν - 2 * M| ≤ A + (R + E) + 2 * U + 2 * O := by
  have hf := failure_discrepancy hμ hν hD hJ hres hexc
  constructor
  · rw [← sum_sub_distrib, ← sum_sdiff (subset_univ F)]
    rw [← sum_sub_distrib] at hf
    exact (abs_add_le _ _).trans (add_le_add ((hK.mass_complement μ ν).trans hprimary) hf)
  have hs := recordNorm_nonneg K μ ν
  have ho : 0 ≤ ∑ a ∈ F, min (μ a) (ν a) :=
    sum_nonneg fun a _ => le_min (hμ a) (hν a)
  rw [fullRecord_norm]
  rw [abs_le] at hf hmodel ⊢
  constructor <;> linarith

/-- A formulation which charges every exceptional overlap against an explicit residual
weight and only asks for a pointwise ratio bound on the remaining tuples. -/
theorem joint_from_ratio (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a) (hD : D ⊆ F)
    (hK : Success K F) (hprimary : recordNorm K μ ν ≤ A)
    (hJ : ∀ a, ∑ b, J a b = if a ∈ F \ D then 1 else 0)
    (hres : recordNorm J μ ν ≤ R) (hexc : ∑ a ∈ D, (μ a + ν a) ≤ E)
    (hmodel : |(∑ a ∈ F, ν a) - M| ≤ U)
    {δ : ℝ} (hδ : 0 ≤ δ) (r : α → ℝ) (hr : ∀ a, 0 ≤ r a)
    (hratio : ∀ a ∈ F, ν a ≤ δ * μ a ∨ μ a ≤ r a)
    (htail : ∑ a ∈ F, r a ≤ O) :
    |(∑ a, μ a) - (∑ a, ν a)| ≤ A + (R + E) ∧
    |recordNorm (fullRecord K F) μ ν - 2 * M| ≤
      A + (R + E) + 2 * U + 2 * (δ * (M + U + (R + E)) + O) := by
  have hf := failure_discrepancy hμ hν hD hJ hres hexc
  have hm : ∑ a ∈ F, μ a ≤ M + U + (R + E) := by
    linarith [(abs_le.mp hf).2, (abs_le.mp hmodel).2]
  apply joint_comparison hμ hν hD hK hprimary hJ hres hexc hmodel
  exact (overlap_le hμ δ hδ r hr hratio).trans
    (add_le_add (mul_le_mul_of_nonneg_left hm hδ) htail)

end BeyondBox.LocalTitchmarsh
