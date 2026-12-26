module

public import BeyondBox.Pairs.Divide

/-!
# The small frequencies use just the zero at the origin
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Scale

variable (S : Scale) (m : Block)

open Octet

variable {R : Experiment BoxIndex} {s : Finset ℤ} {a : ℤ → ℂ} {C : ℝ}

theorem count (s : Finset ℤ) : ((S.below s 10001).card:ℝ) ≤ 5 * S.top 10001 := by
  have hh := S.top_large (show 10001 ≤ 10001 by rfl)
  have he := interval (fun k : ℤ => (k:ℝ)) hh (s := S.below s 10001)
    (fun x _ => ⟨x,rfl⟩) (fun x h => by linarith [(mem_filter.mp h).2])
  rw [card_image_of_injective _ Int.cast_injective] at he
  exact he

theorem trivial (w : R.Sample) (k : ℤ) : |R.phi w k| ≤ 1 := by
  simp only [Experiment.phi,abs_prod]
  apply prod_le_one₀ (fun _ _ => prod_nonneg (fun _ _ => abs_nonneg _))
  exact fun _ _ => prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_cos_le_one _)

theorem coefficient (hC : 0 ≤ C) (ha : ∀ k ∈ s, ‖a k‖ ≤ C * |(k:ℝ)| / S.P^2)
    {i : ℕ} {k : ℤ} (h : k ∈ S.below s i) : ‖a k‖ ≤ C * S.top i / S.P^2 := by
  obtain ⟨hk,hi⟩ := mem_filter.mp h
  exact (ha k hk).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi hC) (by positivity))

theorem low (hC : 0 ≤ C) (ha : ∀ k ∈ s, ‖a k‖ ≤ C * |(k:ℝ)| / S.P^2)
    (w : R.Sample) (x : ℝ) :
    ‖poly (S.below s 10001) (R.filterCoeff a w) x‖ ≤ 5*C * exp (-10080*S.q) := by
  have hp := S.period_pos
  have hl := S.top_large (show 10001 ≤ 10001 by rfl)
  calc
    _ ≤ ∑ _ ∈ S.below s 10001, C * S.top 10001 / S.P^2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro k hk
      rw [norm_mul,abs_wave,mul_one,Experiment.filterCoeff,norm_mul,Complex.norm_real,
        Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) (trivial w k)).trans (S.coefficient hC ha hk)
    _ ≤ 5 * S.top 10001 * (C * S.top 10001 / S.P^2) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (S.count s) (by positivity)
    _ = 5*C * exp (-20000*S.q) := by
      rw [last,show -20000*S.q = -10000*S.q + -10000*S.q by ring,exp_add]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [S.pos])) (by positivity)

end Scale

end BeyondBox.Pairs
