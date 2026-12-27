module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Converting weighted height counts to power laws
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter

/-- Substitute the positive real root. No monotonicity of the target
counting function is required. -/
theorem power_scale {m n : ℕ} {A : ℝ} {F : ℝ → ℝ} (hA : 0 < A) (hn : 0 < n)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ H : ℝ in atTop, c * H^m ≤ F (A * H^n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, c * Y^((m : ℝ)/n) ≤ F Y := by
  obtain ⟨c,hc,h⟩ := h
  let r := (m : ℝ) / n
  refine ⟨c / A^r, by positivity, ?_⟩
  have ht : Tendsto (fun Y : ℝ => (Y / A)^((n : ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp (tendsto_id.atTop_div_const hA)
  filter_upwards [ht.eventually h,eventually_gt_atTop (0 : ℝ)] with Y hy hY
  let H := (Y / A)^((n : ℝ)⁻¹)
  have hH : 0 < H := by unfold H; positivity
  have hpow : A * H^n = Y := by
    unfold H
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne', mul_div_cancel₀ _ hA.ne']
  have heq : Y^r = A^r * H^m := by
    calc
      _ = (A * H^n)^r := by rw [hpow]
      _ = A^r * H^m := by
        rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_natCast_mul hH.le,
          show (n : ℝ) * r = m by unfold r; field_simp, Real.rpow_natCast]
  change c * H^m ≤ F (A * H^n) at hy
  rw [hpow] at hy
  change c / A^r * Y^r ≤ _
  rw [heq, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact hy

end BeyondBox.WeightedDiagonal
