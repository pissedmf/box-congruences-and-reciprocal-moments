module

public import BeyondBox.FieldProducts.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Converting specialization counts into proportions
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts

/-- A specialization upper estimate, allowing a finite initial range. -/
def SpecializationUpper (S : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop, S X ≤ C * X ^ a

/-- The full count, with the power exponent and any logarithmic gain. -/
def FieldLower (N : ℝ → ℝ) (b : ℝ) (k : ℕ) : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ X : ℝ in atTop, c * X ^ b * (log X) ^ k ≤ N X

def Proportion (S N : ℝ → ℝ) (a : ℝ) (k : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop, S X / N X ≤ C * X ^ a / (log X) ^ k

/-- The input form used by the upper estimate in the specialization section. -/
theorem upper_eventual {S : ℝ → ℝ} {a : ℝ}
    (h : ∃ C > (0 : ℝ), ∀ X : ℝ, 1 ≤ X → S X ≤ C * X ^ a) :
    SpecializationUpper S a := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, (eventually_ge_atTop _).mono fun X hX ↦ h X hX⟩

/-- Combining two field counts, keeping the precise saving. -/
theorem proportion_of_counts {S N : ℝ → ℝ} {a b : ℝ} {k : ℕ}
    (hs : SpecializationUpper S a) (hn : FieldLower N b k) :
    Proportion S N (a - b) k := by
  obtain ⟨C, hC, hS⟩ := hs
  obtain ⟨c, hc, hN⟩ := hn
  refine ⟨C / c, by positivity, ?_⟩
  filter_upwards [hS, hN, eventually_gt_atTop 1] with X hS hN hX
  have hx := lt_trans zero_lt_one hX
  have hl := log_pos hX
  have hn' : 0 < N X := lt_of_lt_of_le (by positivity) hN
  rw [div_le_iff₀ hn']
  calc
    _ ≤ C * X ^ a := hS
    _ = C / c * X ^ (a - b) / (log X) ^ k * (c * X ^ b * (log X) ^ k) := by
      rw [rpow_sub hx]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

/-- A strict power saving gives every fixed logarithmic saving. -/
theorem Proportion.to_log {S N : ℝ → ℝ} {a : ℝ} (h : Proportion S N a 0)
    (ha : a < 0) (k : ℕ) : Proportion S N 0 k := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  have ho := isLittleO_log_rpow_rpow_atTop (k : ℝ) (neg_pos.mpr ha)
  filter_upwards [h, ho.def zero_lt_one, eventually_gt_atTop 1] with X hu hl hX
  have hx := lt_trans zero_lt_one hX
  have hlog := log_pos hX
  have hp : (log X) ^ k ≤ X ^ (-a) := by
    simpa [Real.norm_eq_abs, abs_of_pos hlog, abs_of_pos (rpow_pos_of_pos hx _)]
      using hl
  rw [rpow_neg hx.le] at hp
  rw [pow_zero, div_one] at hu
  rw [rpow_zero, mul_one, le_div_iff₀ (pow_pos hlog k)]
  calc
    _ ≤ C * X ^ a * (log X) ^ k := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ C * X ^ a * (X ^ a)⁻¹ := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by field_simp

/-- The power saving in the symmetric quotient case. -/
theorem wreath_proportion {m g : ℝ} (hm : 0 < m) (hg : 2 ≤ g) {S N : ℝ → ℝ}
    (hs : SpecializationUpper S (1 / (m + g - 1))) (hn : FieldLower N (1 / m) 0) :
    Proportion S N (-(g - 1) / (m * (m + g - 1))) 0 := by
  have hmg : 0 < m + g - 1 := by linarith
  have he : -(g - 1) / (m * (m + g - 1)) = 1 / (m + g - 1) - 1 / m := by
    field_simp
    ring
  rw [he]
  exact proportion_of_counts hs hn

end BeyondBox.FieldProducts
