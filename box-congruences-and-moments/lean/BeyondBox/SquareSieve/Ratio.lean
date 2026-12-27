module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The ratio in the prescribed-square construction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

/-- The number of admissible parameters has scale `H ^ (5 - κ)` and the
squarefree remainders have scale `H ^ (9 - 2 * κ)`. -/
def ratio (κ : ℝ) : ℝ := (5 - κ) / (9 - 2 * κ)

theorem ratio_strict {κ κ' : ℝ} (h : κ < κ') (h' : κ' < 9 / 2) :
    ratio κ < ratio κ' := by
  rw [ratio, ratio, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem ratio_gap {κ : ℝ} (h : κ < 9 / 2) :
    55 / 94 - ratio κ = (25 / 16 - κ) / ((47 / 8) * (9 - 2 * κ)) := by
  have hd : 0 < 9 - 2 * κ := by linarith
  unfold ratio
  generalize hd' : 9 - 2 * κ = d at hd ⊢
  field_simp
  rw [← hd']
  ring

theorem ratio_table :
    ratio 0 = 5 / 9 ∧ ratio 0 / 30 = 1 / 54 ∧
    ratio (3 / 2) = 7 / 12 ∧ ratio (3 / 2) / 30 = 7 / 360 ∧
    ratio (25 / 16) = 55 / 94 ∧ ratio (25 / 16) / 30 = 11 / 564 ∧
    ratio (25 / 16) / 2 = 55 / 188 ∧
    ratio 2 = 3 / 5 ∧ ratio 2 / 30 = 1 / 50 ∧
    ratio 4 = 1 ∧ ratio 4 / 30 = 1 / 30 := by
  norm_num [ratio]

/-- Leave room for the logarithmic loss as well as the strict endpoint. -/
theorem choose_ratio {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 3 / 2 < κ ∧ κ < 25 / 16 ∧
      (9 - 2 * κ) * (55 / 94 - ε) < 5 - κ := by
  let d := min (1 / 32 : ℝ) ε
  have hd : 0 < d := lt_min (by norm_num) hε
  have hu : d ≤ 1 / 32 := min_le_left _ _
  have he : d ≤ ε := min_le_right _ _
  refine ⟨25 / 16 - d, by linarith, by linarith, ?_⟩
  nlinarith [mul_pos hd hε]

theorem choose_sieve {l : ℝ} (h : 0 < l) :
    ∃ δ : ℝ, 0 < δ ∧ δ < l / 3 ∧ δ < (3 / 8) / 2 := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (show 0 < l / 3 by positivity)
    (show (0 : ℝ) < (3 / 8) / 2 by norm_num))
  exact ⟨δ, hδ, (lt_min_iff.mp hδ').1, (lt_min_iff.mp hδ').2⟩

/-- The terminal saving must absorb the short-frequency range. -/
theorem frequency_threshold (κ : ℝ) :
    2 * κ - 3 < 1 / 8 ↔ κ < 25 / 16 := by constructor <;> intro h <;> linarith

/-- Independently, the multiplicity comparison fails from κ = 2 on. -/
theorem multiplicity_threshold {κ s : ℝ} (hs : 0 ≤ s)
    (h : 9 + κ * s < 2 * s) : κ < 2 := by
  by_contra! hκ
  nlinarith

/-- The first two levels cannot be forced to grow from the bound on pairs
of levels when κ ≥ 2, even before a loss in the triple count. -/
theorem level_threshold (κ : ℝ) :
    1 + κ < 5 - κ ↔ κ < 2 := by constructor <;> intro h <;> linarith

theorem fixed_q_threshold (κ : ℝ) (h : 0 < κ) : 5 - 2 * κ < 5 - κ := by linarith

end BeyondBox.SquareSieve
