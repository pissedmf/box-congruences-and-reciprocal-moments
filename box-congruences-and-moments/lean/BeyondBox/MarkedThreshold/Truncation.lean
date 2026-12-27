module

public import BeyondBox.MarkedThreshold.Large
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Simultaneous logarithmic choices of the sieve cutoff and Brun order
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

def cutoffSize (T : ℝ) (b : ℕ) := ⌊T^b⌋₊ + 1
def sieveOrder (T : ℝ) (p : ℕ) := ⌊2 * (p + 8 : ℝ) * log T⌋₊ + 1

theorem cutoffSize_bounds {T : ℝ} (hT : 2 ≤ T) (b : ℕ) :
    T^b ≤ (cutoffSize T b:ℝ) ∧ (cutoffSize T b:ℝ) ≤ T^(b+1) := by
  have ht : 1 ≤ T := by linarith
  have hp : 0 < T := by linarith
  unfold cutoffSize
  push_cast
  refine ⟨(Nat.lt_floor_add_one _).le,?_⟩
  rw [pow_succ]
  nlinarith [one_le_pow₀ (n := b) ht, Nat.floor_le (by positivity : 0 ≤ T^b)]

theorem cutoffSize_log {T : ℝ} {b : ℕ} (hT : 2 ≤ T)
    (h : (b+1:ℝ)*log T ≤ T) : log (cutoffSize T b) ≤ T := by
  have hp : 0 < T := by linarith
  have hl := (cutoffSize_bounds hT b).1
  have ht := log_le_log (lt_of_lt_of_le (by positivity) hl) (cutoffSize_bounds hT b).2
  rw [log_pow] at ht
  push_cast at ht
  exact ht.trans h

theorem sieveOrder_bounds {T : ℝ} {p : ℕ} (hT : 2 ≤ T)
    (h : 2 * (p+8:ℝ) * log T + 1 ≤ T) :
    2 * (p+8:ℝ) * log T ≤ sieveOrder T p ∧ (sieveOrder T p : ℝ) ≤ T := by
  have hh := log_nonneg (by linarith : 1 ≤ T)
  unfold sieveOrder
  push_cast
  exact ⟨(Nat.lt_floor_add_one _).le,
    (add_le_add (Nat.floor_le (by positivity)) le_rfl).trans h⟩

theorem sieveOrder_power {T : ℝ} {p j : ℕ} (hT : 1 ≤ T)
    (hj : 2 * (p+8:ℝ) * log T ≤ j) : T^(p+8) ≤ (2:ℝ)^j := by
  have hp : 0 < T := lt_of_lt_of_le zero_lt_one hT
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left half_log_two (Nat.cast_nonneg j)]

theorem sieve_order_error {T : ℝ} {p w j : ℕ} (hT : 256 ≤ T)
    (hj : 2 * (p+8:ℝ) * log T ≤ j) (hw : log w ≤ T) :
    (4 * (1 + 4 * log w))^4 / 2^j ≤ 1/T^p := by
  have hp : 0 < T := by linarith
  have hl := log_natCast_nonneg w
  have he : 4 * (1 + 4 * log w) ≤ T^2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 4)
    (by positivity)).trans ?_
  rw [← pow_mul, mul_comm _ (T^p), ← pow_add]
  exact sieveOrder_power (by linarith) hj

theorem distribution_level {T : ℝ} {w j : ℕ} (hw : log w ≤ T) (hj : (j:ℝ) ≤ T) :
    log (w^j : ℕ) ≤ T^2 := by
  rw [Nat.cast_pow,log_pow,sq]
  exact mul_le_mul hj hw (log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hj)

end BeyondBox.MarkedThreshold
