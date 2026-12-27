module

public import BeyondBox.MarkedThreshold.Frame

/-!
# Primary and reserve intervals from the labelled-factor parameters
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

variable {α : Type*} {X : ℕ} {L ρ η : ℝ} {a : α → ℝ}

def layout (X : ℕ) (L ρ η : ℝ) (a : α → ℝ) : Layout α where
  Y := X
  cap := divisions L
  low := L^(ρ+η)
  mid := fun i => L^(a i - 2*η)
  top := fun i => L^(a i - η)

theorem lower_band (hL : 1 ≤ L) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (ha : ∀ i, ρ + 8 * η ≤ a i) (u : Slot α) :
    L^η ≤ (layout X L ρ η a).lower u := by
  simp only [Layout.lower,layout]
  split <;> apply rpow_le_rpow_of_exponent_le hL <;> linarith [ha u.2.1]

theorem upper_band (hL : 1 ≤ L) (hη : 0 < η) (ha : ∀ i, a i ≤ 1/2) (u : Slot α) :
    (layout X L ρ η a).upper u ≤ L^(1/2-η) := by
  simp only [Layout.upper,layout]
  split <;> apply rpow_le_rpow_of_exponent_le hL <;> linarith [ha u.2.1]

theorem band_indices (hL : 1 ≤ L) (hη : 0 < η) (ha : ∀ i, a i ≤ 1/2)
    (u : Slot α) (j : ℕ) :
    j ∈ (layout X L ρ η a).indices u ↔ j % 4 = u.2.2.val ∧
      (layout X L ρ η a).lower u ≤ (2:ℝ)^j ∧
      (2:ℝ)^(j+1) ≤ (layout X L ρ η a).upper u := by
  apply Layout.exact_indices
  refine (upper_band hL hη ha u).trans ?_
  have he : L^(1/2-η) ≤ L^((1:ℝ)) := rpow_le_rpow_of_exponent_le hL (by linarith)
  rw [rpow_one] at he
  exact he.trans (covered (zero_lt_one.trans_le hL))

end BeyondBox.MarkedThreshold
