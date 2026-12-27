module

public import BeyondBox.BilliardLaw.Comparison
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The price of discarding prime ranges
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- Polynomial losses on a geometrically decreasing sequence are summable. -/
theorem summable_geom_poly (d : ℕ) {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    Summable (fun n : ℕ => (1 + (n : ℝ)) ^ d * q ^ n) := by
  have hq' : ‖q‖ < 1 := by rwa [norm_eq_abs, abs_of_pos hq]
  have hs := summable_pow_mul_geometric_of_norm_lt_one d hq'
  have hshift := (summable_nat_add_iff 1).mpr hs
  have ht := hshift.mul_right q⁻¹
  refine ht.congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℝ), pow_succ]
  field_simp

theorem geom_poly_bound (d : ℕ) {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (1 + (n : ℝ)) ^ d * q ^ n ≤ C := by
  have hs := summable_geom_poly d hq hu
  let C := ∑' n : ℕ, (1 + (n : ℝ)) ^ d * q ^ n
  have h (n : ℕ) : (1 + (n : ℝ)) ^ d * q ^ n ≤ C := by
    simpa using hs.sum_le_tsum {n} (fun _ _ => by positivity)
  exact ⟨C, lt_of_lt_of_le (by positivity) (h 0), h⟩

/-- Choose the smallest dyadic scale at least as large as a prescribed ratio. -/
theorem exists_scale {r : ℝ} (hr : 1 ≤ r) : ∃ n : ℕ, r ≤ X n ∧ X n ≤ 2 * r := by
  have he : ∃ n : ℕ, r ≤ X n := (X_tendsto.eventually_ge_atTop r).exists
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  cases h : Nat.find he with
  | zero =>
    rw [X, pow_zero]
    linarith
  | succ n =>
    have hu := Nat.find_min he (show n < Nat.find he by omega)
    rw [X_add, show X 1 = 2 by norm_num [X]]
    change ¬ r ≤ X n at hu
    linarith

theorem one_add_le_scale (n : ℕ) : 1 + (n : ℝ) ≤ X n := by
  induction n with
  | zero => norm_num [X]
  | succ n ih =>
    rw [X_add, show X 1 = 2 by norm_num [X]]
    push_cast
    linarith [X_one_le n]

def binDensity (n : ℕ) : ℝ := (2 : ℝ) ^ (-c * n) / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)

def prefixCost : ℝ := 2 ^ c * (1 / log 2) ^ (1 / 20 : ℝ)

theorem prefixCost_ge : 1 ≤ prefixCost := by
  unfold prefixCost
  exact one_le_mul_of_one_le_of_one_le
    (one_le_rpow (by norm_num) c_pos.le)
    (one_le_rpow ((le_div_iff₀ (by positivity : 0 < log 2)).mpr
      (by linarith [log_two_lt_d9])) (by norm_num))

theorem prefixCost_lt : prefixCost < 2 ^ (7 / 40 : ℝ) := by
  have hc : c * log 2 < (29 / 200) * log 2 :=
    mul_lt_mul_of_pos_right c_lt (by positivity)
  unfold prefixCost
  rw [← log_lt_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_rpow (by positivity), log_rpow (by positivity),
    log_div (by positivity) (by positivity), log_one]
  linarith [loglog_two_lower, log_two_gt_d9]

theorem prefixBound_le {m l : ℕ} (hl : l ≤ m) :
    prefixBound m l ≤ binDensity m * ((1 + ((m - l : ℕ) : ℝ)) ^ 4 * prefixCost ^ (m - l)) := by
  let u := m - l
  have he : (m : ℝ) = l + (u : ℝ) := by exact_mod_cast (show m = l + u by omega)
  have h : (m : ℝ) + 1 ≤ ((l : ℝ) + 1) * (1 + u) := by nlinarith
  have hh := rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [mul_rpow (by positivity) (by positivity)] at hh
  have hlarge : (1 + (u : ℝ)) ^ (3/2 : ℝ) ≤ (1 + (u : ℝ)) ^ 2 := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by simp) (by norm_num)
  have ht := hh.trans (mul_le_mul_of_nonneg_left hlarge (by positivity))
  have hpow : (2 : ℝ) ^ (-c * l) = (2 : ℝ) ^ (-c * m) * ((2 : ℝ) ^ c) ^ u := by
    rw [← rpow_mul_natCast (by norm_num), ← rpow_add (by norm_num : (0 : ℝ) < 2), he]
    congr 1
    ring
  unfold prefixBound binDensity prefixCost
  change _ / _ * (1 + (u : ℝ)) ^ 2 * (1 / log 2) ^ ((1 / 20 : ℝ) * u) ≤
    _ * ((1 + (u : ℝ)) ^ 4 * _ ^ u)
  rw [hpow, mul_pow _ _ u, rpow_mul_natCast (by positivity) (1 / 20 : ℝ)]
  field_simp
  exact ht

theorem prefix_loss :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, ∀ r : ℝ, 1 ≤ r →
      ∃ l ≤ m, prefixBound m l ≤ L * binDensity m * r ^ (7 / 20 : ℝ) ∧
        (l ≠ 0 → (1 + ((m - l : ℕ) : ℝ)) * r ≤ 2 * X (m - l)) := by
  let y := (2 : ℝ) ^ (7 / 40 : ℝ)
  have hy : 0 < y := by unfold y; positivity
  have hg := lt_of_lt_of_le zero_lt_one prefixCost_ge
  have h := div_lt_one hy |>.mpr prefixCost_lt
  obtain ⟨C,hC,hbound⟩ := geom_poly_bound 4 (div_pos hg hy) h
  refine ⟨C * 2 ^ (7 / 20 : ℝ), by positivity, ?_⟩
  intro m r hr
  obtain ⟨n,hn,hu⟩ := exists_scale hr
  let l := m - 2 * n
  let u := m - l
  have hl : l ≤ m := Nat.sub_le _ _
  have hu' : u ≤ 2 * n := by omega
  refine ⟨l, hl, (prefixBound_le hl).trans ?_, ?_⟩
  · have hq := hbound u
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hq
    have h₁ : y ^ u ≤ y ^ (2 * n) := pow_le_pow_right₀
      (one_le_rpow (by norm_num) (by norm_num)) hu'
    have h₂ : y ^ (2 * n) = (X n) ^ (7 / 20 : ℝ) := by
      unfold y X
      rw [← rpow_mul_natCast (by norm_num), ← rpow_natCast_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h₂] at h₁
    have h₃ := h₁.trans (rpow_le_rpow (X_pos n).le hu (by norm_num))
    rw [mul_rpow (by norm_num) (by linarith)] at h₃
    have hb : 0 < binDensity m := by unfold binDensity; positivity
    refine (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left h₃ hC.le)) hb.le).trans ?_
    exact le_of_eq (by ring)
  · intro hl'
    have hu'' : m - l = n + n := by omega
    rw [hu'', X_add, Nat.cast_add]
    have h₁ : 1 + ((n : ℝ) + n) ≤ 2 * X n := by linarith [one_add_le_scale n]
    exact (mul_le_mul h₁ hn (by linarith) (by have := X_pos n; positivity)).trans
      (le_of_eq (mul_assoc _ _ _))

end BeyondBox.BilliardLaw
