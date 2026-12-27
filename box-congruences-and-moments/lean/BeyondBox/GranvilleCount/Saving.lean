module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Power saving estimates for the counts
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

/-- Uniform power saving after a main term of degree `j`. -/
def PowerSaving (j : ℕ) (S : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |S T - c * T^j| ≤ C * T ^ ((j:ℝ) - κ)

/-- A power saving between two functions, with no common main term specified. -/
def Close (j : ℕ) (S R : ℝ → ℝ) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |S T - R T| ≤ C * T ^ ((j:ℝ) - κ)

variable {j : ℕ} {S R U : ℝ → ℝ} {c : ℝ}

protected theorem Close.trans (h : Close j S R) (g : Close j R U) : Close j S U := by
  obtain ⟨a, C, ha, hC, h⟩ := h
  obtain ⟨b, D, hb, hD, g⟩ := g
  refine ⟨min a b, C + D, lt_min ha hb, add_pos hC hD, ?_⟩
  filter_upwards [h, g, eventually_ge_atTop (1 : ℝ)] with t ht gt ht1
  rw [add_mul]
  refine (abs_sub_le _ (R t) _).trans (add_le_add (ht.trans ?_) (gt.trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
      (sub_le_sub_left (min_le_left a b) _)) hC.le
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
      (sub_le_sub_left (min_le_right a b) _)) hD.le

theorem Close.transfer (h : Close j S R) (g : PowerSaving j R c) : PowerSaving j S c :=
  h.trans (U := fun t ↦ c * t ^ j) g

theorem Close.of_bound {C b : ℝ} (hC : 0 < C) (hb : b < j)
    (h : ∀ᶠ t : ℝ in atTop, |S t - R t| ≤ C * t ^ b) : Close j S R := by
  exact ⟨j - b, C, sub_pos.mpr hb, hC, by simpa only [sub_sub_cancel] using h⟩

end BeyondBox.GranvilleCount
