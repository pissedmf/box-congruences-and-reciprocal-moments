module

public import BeyondBox.TwistAsymptotic.Scale
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Reduced quadratic approximants outside the exceptional tests
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Small denominator alternative for a frequency. -/
def resonant (t N ξ : ℝ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ t ^ 40 ∧ ∃ a : ℤ, |(d : ℝ) * ξ - a| ≤ t ^ 40 / N ^ 2

/-- Use Dirichlet approximation with the exact floor of N²/t⁴⁰.
The rational produced by Mathlib is already reduced. -/
theorem minor_approximation {t N ξ : ℝ} (ht : 1 ≤ t) (hn : t ^ 40 ≤ N)
    (h : ¬ resonant t N ξ) :
    ∃ q : ℚ, t ^ 40 ≤ (q.den : ℝ) ∧ (q.den : ℝ) * t ^ 40 ≤ N ^ 2 ∧
      |ξ - q| ≤ 1 / (q.den : ℝ) ^ 2 := by
  let m := ⌊N ^ 2 / t ^ 40⌋₊
  have ht' := one_pos.trans_le ht
  have hn' := (pow_pos ht' 40).trans_le hn
  have hone : 1 ≤ N := (one_le_pow₀ ht).trans hn
  have hm : 0 < m := by
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (by positivity), one_mul]
    exact hn.trans (by nlinarith)
  obtain ⟨q, hq, hqm⟩ := Real.exists_rat_abs_sub_le_and_den_le ξ hm
  have hq' : (q.den : ℝ) ≤ m := by exact_mod_cast hqm
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hi : (q.den : ℝ) * t ^ 40 ≤ N ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (hq'.trans (Nat.floor_le (by positivity)))
  refine ⟨q, ?_, hi, hq.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  · by_contra! he
    refine h ⟨q.den, q.den_pos, he.le, q.num, ?_⟩
    have hx : (q.den : ℝ) * (q : ℝ) = q.num := by
      rw [Rat.cast_def, mul_div_cancel₀ _ hp.ne']
    have hl : N ^ 2 / t ^ 40 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    calc
      _ = (q.den : ℝ) * |ξ - q| := by
        rw [← hx, ← mul_sub, abs_mul, abs_of_pos hp]
      _ ≤ (q.den : ℝ) * (1 / (((m : ℝ) + 1) * q.den)) :=
        mul_le_mul_of_nonneg_left hq hp.le
      _ = 1 / ((m : ℝ) + 1) := by field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
        exact ((div_lt_iff₀ (by positivity)).mp hl).le
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le

end BeyondBox.TwistAsymptotic
