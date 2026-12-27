module

public import BeyondBox.GranvilleCount.Saving
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# One-sided power savings and the change of height parameter
-/

@[expose] public section

noncomputable section

open Filter BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- A one-sided power saving relative to a degree-`j` count. -/
def Saved (j : ℕ) (u : ℝ → ℝ) : Prop :=
  ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop, u T ≤ C * T ^ ((j:ℝ) - κ)

variable {j n : ℕ} {u v : ℝ → ℝ} {c : ℝ}

theorem Saved.add (hu : Saved j u) (hv : Saved j v) :
    Saved j (fun t ↦ u t + v t) := by
  obtain ⟨a, C, ha, hC, h⟩ := hu
  obtain ⟨b, D, hb, hD, g⟩ := hv
  refine ⟨min a b, C + D, lt_min ha hb, add_pos hC hD, ?_⟩
  filter_upwards [h, g, eventually_ge_atTop (1 : ℝ)] with t ht gt ht1
  rw [add_mul]
  refine add_le_add (ht.trans ?_) (gt.trans ?_)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
      (sub_le_sub_left (min_le_left a b) _)) hC.le
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
      (sub_le_sub_left (min_le_right a b) _)) hD.le

theorem Saved.of_bound {b C : ℝ} (hC : 0 < C) (hb : b < j)
    (h : ∀ᶠ t : ℝ in atTop, u t ≤ C * t ^ b) : Saved j u :=
  ⟨j - b, C, sub_pos.mpr hb, hC, by simpa only [sub_sub_cancel] using h⟩

theorem Saved.constant (hj : 0 < j) (C : ℝ) : Saved j (fun _ ↦ C) := by
  refine Saved.of_bound (show 0 < max C 1 from lt_of_lt_of_le one_pos (le_max_right _ _))
    (show (0:ℝ) < j by exact_mod_cast hj) ?_
  exact Eventually.of_forall fun t ↦ by simp

theorem Saved.mono (h : Saved j v) (hle : ∀ᶠ t : ℝ in atTop, u t ≤ v t) : Saved j u := by
  obtain ⟨a, C, ha, hC, h⟩ := h
  refine ⟨a, C, ha, hC, ?_⟩
  filter_upwards [hle, h] with t ht gt using ht.trans gt

theorem divide_main_term {d : ℝ} (hd : 0 < d)
    (h : PowerSaving j (fun t ↦ d * u t) c) : PowerSaving j u (c / d) := by
  obtain ⟨a, C, ha, hC, h⟩ := h
  refine ⟨a, C / d, ha, div_pos hC hd, ?_⟩
  filter_upwards [h] with t ht
  rw [div_mul_eq_mul_div C d, le_div_iff₀ hd]
  have hfactor : (u t - c / d * t ^ j) * d = d * u t - c * t ^ j := by
    field_simp
  rw [← hfactor, abs_mul, abs_of_pos hd] at ht
  exact ht

/-- The asserted form of a power-saving asymptotic in the original
parameter. Positivity of the coefficient is recorded separately so this
also covers a residue class with zero main term. -/
def MainTerm (u : ℝ → ℝ) (c a : ℝ) : Prop :=
  ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    |u X - c * X ^ a| ≤ C * X ^ (a - β)

/-- Substitute `T = X^(1/n)` without rounding either height parameter. -/
theorem to_main_term (hn : 0 < n)
    (h : PowerSaving j (fun t ↦ u (t^n)) c) :
    MainTerm u c ((j:ℝ) / n) := by
  obtain ⟨a, C, ha, hC, h⟩ := h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨a / n, C, div_pos ha hn', hC, ?_⟩
  have ht := tendsto_rpow_atTop (one_div_pos.mpr hn')
  filter_upwards [ht.eventually h, eventually_gt_atTop (0:ℝ)] with X hh hX
  have hl : (X ^ (1 / (n:ℝ))) ^ n = X := by
    rw [← Real.rpow_mul_natCast hX.le, one_div, inv_mul_cancel₀ hn'.ne', Real.rpow_one]
  have hm : (X ^ (1 / (n:ℝ))) ^ j = X ^ ((j:ℝ) / n) := by
    rw [← Real.rpow_mul_natCast hX.le]
    congr 1
    ring
  rw [hl, hm, ← Real.rpow_mul hX.le, show (1 / (n:ℝ)) * (j - a) =
      (j:ℝ)/n - a/n by ring] at hh
  exact hh

end BeyondBox.GranvilleTwists
