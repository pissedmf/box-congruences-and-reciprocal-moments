module

public import BeyondBox.MultiplierMoment.Defs
public import BeyondBox.Targets.Expansion
public import BeyondBox.Tail.Divisor

/-!
# Uniform control of divisor and logarithmic losses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open BeyondBox.Pairs BeyondBox.Pairs.Targets

open Filter Real

/-- Finite cost available uniformly up to a specified height. -/
structure Cost (B : ℕ) (T : ℝ) : Prop where
  one : 1 ≤ T
  tau : ∀ n : ℕ, n ≤ B → (n.divisors.card : ℝ) ≤ T
  harm : ∀ n : ℕ, n ≤ B → height n ≤ T

theorem Cost.pos {B T} (h : Cost B T) : 0 < T := zero_lt_one.trans_le h.one

theorem Cost.mono {B T b} (h : Cost B T) (hb : b ≤ B) : Cost b T :=
  ⟨h.one, fun n hn => h.tau n (hn.trans hb), fun n hn => h.harm n (hn.trans hb)⟩

private theorem eventually_small (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Cost (X ^ d) ((X : ℝ) ^ ε) := by
  let δ := min 1 (ε / (2 * ((d : ℝ) + 1)))
  have hd : 0 < δ := by unfold δ; positivity
  have hdl : δ ≤ 1 := min_le_left _ _
  have hd' : (d : ℝ) * δ ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * ((d : ℝ) + 1))).mp
      (min_le_right (1 : ℝ) (ε / (2 * ((d : ℝ) + 1))))
    change δ * _ ≤ _ at h
    nlinarith
  have hr := (tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hr.eventually (eventually_ge_atTop (Tail.cost δ)),
    hr.eventually (eventually_ge_atTop (8 / δ))] with X hx hc hl
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hv : 0 < (X : ℝ) := zero_lt_one.trans_le hx'
  have hs : (X : ℝ) ^ ε = (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := by
    rw [← rpow_add hv, add_halves]
  have hb (n : ℕ) (hn : n ≤ X ^ d) :
      (n : ℝ) ^ δ ≤ (X : ℝ) ^ (ε / 2) := by
    refine (rpow_le_rpow (Nat.cast_nonneg n) (show (n:ℝ) ≤ (X:ℝ)^d by exact_mod_cast hn) hd.le).trans ?_
    rw [← rpow_natCast_mul hv.le]
    exact rpow_le_rpow_of_exponent_le hx' hd'
  refine ⟨one_le_rpow hx' he.le, ?_, ?_⟩
  · intro n hn
    by_cases h : n = 0
    · simp only [h, Nat.divisors_zero, card_empty, Nat.cast_zero]; positivity
    refine (Tail.pointwise (Nat.pos_of_ne_zero h) hd hdl).trans ?_
    rw [mul_comm δ, ← rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)), hs]
    exact mul_le_mul hc (hb n hn) (by positivity) (by positivity)
  intro n hn
  by_cases h : n = 0
  · simp only [h, height, Nat.cast_zero, add_zero, log_one, mul_zero]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  refine le_trans (b := 8 / δ * (n : ℝ) ^ δ) ?_ ?_
  · rw [height, div_mul_eq_mul_div, le_div_iff₀ hd]
    have hu := log_le_log (by positivity : 0 < 1 + (n : ℝ)) (show 1 + (n : ℝ) ≤ 2 * n by linarith)
    rw [log_mul (by norm_num) hn0.ne'] at hu
    have hs' := log_le_sub_one_of_pos (rpow_pos_of_pos hn0 δ)
    rw [log_rpow hn0] at hs'
    have ht := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [mul_le_mul_of_nonneg_left (show log (1 + n) ≤ 1 + log n by linarith) hd.le,
      rpow_pos_of_pos hn0 δ]
  rw [hs]
  exact mul_le_mul hl (hb n hn) (by positivity) (by positivity)

/-- Absorb any fixed power of the common cost into an arbitrary power of the scale. -/
theorem eventually_cost (d k : ℕ) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ T : ℝ, Cost (X ^ d) T ∧ C * T ^ k ≤ (X : ℝ) ^ ε := by
  let δ := ε / ((k : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have hr := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, eventually_small d hd,
    hr.eventually (eventually_ge_atTop C)] with X hx hc hl
  have hv : 0 < (X : ℝ) := by exact_mod_cast hx
  refine ⟨_, hc, (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ ((X:ℝ)^δ)^k)).trans ?_⟩
  change (X : ℝ) ^ δ * _ ≤ _
  rw [← rpow_mul_natCast hv.le, ← rpow_add hv, show δ + δ * (k : ℝ) = ε by
    unfold δ; field_simp; ring]

end BeyondBox.MultiplierMoment
