module

public import BeyondBox.TwistAsymptotic.Scale
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

/-!
# The two dyadic choices that supply the remaining logarithms
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

def window (a b Y : ℝ) : Finset ℕ := Ioc ⌊a * Y⌋₊ ⌊b * Y⌋₊

theorem window_location {a b Y : ℝ} (hb : 0 < b) (hY : 0 < Y) {i : ℕ}
    (hi : i ∈ window a b Y) : a * Y < i ∧ (i : ℝ) ≤ b * Y := by
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  exact ⟨Nat.lt_of_floor_lt hl, (Nat.le_floor_iff (by positivity)).mp hu⟩

theorem window_size {a b Y : ℝ} (ha : 0 < a) (hb : a < b) (hY : 0 < Y)
    (h : 2 ≤ (b - a) * Y) :
    (b - a) * Y / 2 ≤ ((window a b Y).card : ℝ) := by
  have hle := Nat.floor_mono (mul_le_mul_of_nonneg_right hb.le hY.le)
  rw [window, Nat.card_Ioc, Nat.cast_sub hle]
  linarith [Nat.floor_le (show 0 ≤ a * Y by positivity), Nat.lt_floor_add_one (b * Y)]

abbrev DyadicIndex := Σ _i : ℕ, ℕ

def dyadicPairs (a b Y : ℝ) : Finset DyadicIndex :=
  (window a b Y).sigma fun i => window 0.002 0.004 i

theorem dyadic_size {a b Y : ℝ} (ha : 0 < a) (hb : a < b) (hY : 0 < Y)
    (h : 2 ≤ (b - a) * Y) (haY : 1000 ≤ a * Y) :
    (b - a) * a / 2000 * Y ^ 2 ≤ ((dyadicPairs a b Y).card : ℝ) := by
  rw [dyadicPairs, card_sigma, Nat.cast_sum]
  calc
    _ = (b - a) * Y / 2 * (a * Y / 1000) := by ring
    _ ≤ ((window a b Y).card : ℝ) * (a * Y / 1000) :=
      mul_le_mul_of_nonneg_right (window_size ha hb hY h) (by positivity)
    _ = ∑ _i ∈ window a b Y, a * Y / 1000 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have h₁ := (window_location (ha.trans hb) hY hi).1
      have h₂ := window_size (a := 0.002) (b := 0.004) (Y := (i : ℝ))
        (by norm_num) (by norm_num) (by linarith) (by linarith)
      linarith

def transitionPairs (a b X : ℝ) : Finset DyadicIndex :=
  dyadicPairs a b (Real.log X / Real.log 2)

theorem many_pairs {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop,
      δ * Real.log X ^ 2 ≤ ((transitionPairs a b X).card : ℝ) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hba := sub_pos.mpr hb
  have ht : Tendsto (fun X : ℝ => Real.log X / Real.log 2) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const h₂
  refine ⟨(b - a) * a / 2000 / Real.log 2 ^ 2, by positivity, ?_⟩
  filter_upwards [ht.eventually_gt_atTop 0,
    (ht.const_mul_atTop hba).eventually_ge_atTop 2,
    (ht.const_mul_atTop ha).eventually_ge_atTop 1000] with X h h' h''
  refine le_trans (le_of_eq ?_) (dyadic_size ha hb h h' h'')
  rw [div_pow]
  ring

/-- The exponents are taken with respect to X. Replacing X by a
fixed positive multiple only changes the logarithmic height by O(1). -/
theorem window_logs {a b X : ℝ} (hb : 0 < b) (hx : 1 < X)
    {p : DyadicIndex} (hp : p ∈ transitionPairs a b X) :
    a * Real.log X < (p.1 : ℝ) * Real.log 2 ∧ (p.1 : ℝ) * Real.log 2 ≤ b * Real.log X := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hl, hu⟩ := window_location hb (div_pos (Real.log_pos hx) h₂) (mem_sigma.mp hp).1
  rw [← mul_div_assoc, div_lt_iff₀ h₂] at hl
  rw [← mul_div_assoc, le_div_iff₀ h₂] at hu
  exact ⟨hl, hu⟩

theorem dyadic_unique {i j : ℕ} {C x : ℝ}
    (hi : C * 2 ^ i ≤ x) (hi' : x < 2 * (C * 2 ^ i))
    (hj : C * 2 ^ j ≤ x) (hj' : x < 2 * (C * 2 ^ j)) (hc : 0 ≤ C) : i = j := by
  have he {m n : ℕ} (h : m < n) : 2 * (C * 2 ^ m) ≤ C * 2 ^ n := by
    rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) hc
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hi'.not_ge ((he h).trans hj))
  · exact h
  · exact False.elim (hj'.not_ge ((he h).trans hi))

end BeyondBox.TwistAsymptotic
