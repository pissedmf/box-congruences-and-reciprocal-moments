module

public import BeyondBox.LocalTitchmarsh.Comparison
public import Mathlib.Algebra.BigOperators.Field

/-!
# Normalising the two record laws by their own masses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

variable {α β : Type*} [Fintype α] [Fintype β]
  {μ ν : α → ℝ} {K : α → β → ℝ}

/-- The variation distance after normalising each input separately. -/
def lawTV (K : α → β → ℝ) (μ ν : α → ℝ) : ℝ :=
  1 / 2 * recordNorm K (fun a => μ a / ∑ i, μ i) (fun a => ν a / ∑ i, ν i)

/-- The change in the norm caused by separate normalisations is controlled by
the discrepancy of the masses. No lower bound on either mass is lost here. -/
theorem normalisation_error (hK : ∀ a b, 0 ≤ K a b) (hrow : ∀ a, ∑ b, K a b = 1)
    (hμ : ∀ a, 0 ≤ μ a) (hm : 0 < ∑ a, μ a) (hn : 0 < ∑ a, ν a) :
    |2 * (∑ a, ν a) * lawTV K μ ν - recordNorm K μ ν| ≤ |(∑ a, μ a) - ∑ a, ν a| := by
  let m := ∑ a, μ a
  let n := ∑ a, ν a
  let d (a : α) := μ a / m - ν a / n
  have hadd (b : β) :
      n * (∑ a, d a * K a b) - (∑ a, (μ a - ν a) * K a b) =
        (n - m) * (∑ a, μ a / m * K a b) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    have hm' : m * (μ a / m) = μ a := mul_div_cancel₀ _ hm.ne'
    have hn' : n * (ν a / n) = ν a := mul_div_cancel₀ _ hn.ne'
    simp only [d]
    rw [← mul_assoc, mul_sub, hn', ← mul_assoc (n - m), sub_mul n m, hm']
    ring
  have hcomp (b : β) :
      abs (n * |∑ a, d a * K a b| - |∑ a, (μ a - ν a) * K a b|) ≤
        |n - m| * (∑ a, μ a / m * K a b) := by
    have hp : 0 ≤ ∑ a, μ a / m * K a b :=
      sum_nonneg fun a _ => mul_nonneg (div_nonneg (hμ a) hm.le) (hK a b)
    have h := abs_abs_sub_abs_le_abs_sub (n * ∑ a, d a * K a b)
      (∑ a, (μ a - ν a) * K a b)
    rwa [hadd, abs_mul, abs_of_nonneg (show 0 ≤ n from hn.le),
      abs_mul, abs_of_nonneg hp] at h
  have hsum : ∑ b, ∑ a, μ a / m * K a b = 1 := by
    rw [sum_comm]
    simp only [← mul_sum, hrow, mul_one, ← sum_div]
    exact div_self hm.ne'
  unfold lawTV recordNorm
  rw [← mul_assoc, show 2 * (∑ a, ν a) * (1 / 2) = n by dsimp [n]; ring,
    mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => hcomp b).trans ?_)
  rw [← mul_sum, hsum, mul_one, abs_sub_comm]

/-- If the common model mass is T and the failure rate is B, then the leading
probability distance is B. The total-mass error enters multiplied by B. -/
theorem lawTV_error {F : Finset α} (hK : Success K F)
    (hμ : ∀ a, 0 ≤ μ a) (hm : 0 < ∑ a, μ a) (hn : 0 < ∑ a, ν a)
    {B T A R E : ℝ} (hB : 0 ≤ B)
    (hmass : |(∑ a, μ a) - (∑ a, ν a)| ≤ A)
    (hnorm : |recordNorm (fullRecord K F) μ ν - 2 * (B * T)| ≤ R)
    (htotal : |(∑ a, ν a) - T| ≤ E) :
    |lawTV (fullRecord K F) μ ν - B| ≤ (A + R + 2 * B * E) / (2 * ∑ a, ν a) := by
  have h := (normalisation_error hK.full_nonneg hK.full_row hμ hm hn).trans hmass
  have hp : 0 < 2 * ∑ a, ν a := mul_pos zero_lt_two hn
  rw [le_div_iff₀ hp, mul_comm, ← abs_of_pos hp, ← abs_mul]
  have hscale := mul_le_mul_of_nonneg_left htotal (mul_nonneg zero_le_two hB)
  have hs : |2 * B * ((∑ a, ν a) - T)| ≤ 2 * B * E := by
    rwa [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hB)]
  rw [abs_le] at h hnorm hs ⊢
  constructor <;> linarith

end BeyondBox.LocalTitchmarsh
