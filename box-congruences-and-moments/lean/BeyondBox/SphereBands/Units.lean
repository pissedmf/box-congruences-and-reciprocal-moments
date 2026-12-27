module

public import BeyondBox.SphereBands.Metrics

/-!
# Logarithms of the monomial metrics
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {n : ℕ} {C : ℝ}

theorem local_expansion {u : ℝ} (hu : 0 < u) (a : Fin n → ℕ)
    (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    -Real.log (u * ∏ i, r i ^ a i) =
      -Real.log u + ∑ i, (a i : ℝ) * (-Real.log (r i)) := by
  have hp : 0 < ∏ i, r i ^ a i :=
    prod_pos fun i _ => pow_pos (hr i) _
  rw [Real.log_mul hu.ne' hp.ne', Real.log_prod (fun i _ => (pow_pos (hr i) _).ne')]
  simp only [Real.log_pow, mul_neg, sum_neg_distrib, neg_add]

theorem bounded_unit {u : ℝ} (h : Real.exp (-C) ≤ u ∧ u ≤ Real.exp C) :
    |-Real.log u| ≤ C := by
  have hp := (Real.exp_pos _).trans_le h.1
  have h₁ := Real.log_le_log (Real.exp_pos _) h.1
  have h₂ := Real.log_le_log hp h.2
  rw [Real.log_exp] at h₁ h₂
  rw [abs_neg]
  exact abs_le.mpr ⟨h₁, h₂⟩

end BeyondBox.SphereBands
