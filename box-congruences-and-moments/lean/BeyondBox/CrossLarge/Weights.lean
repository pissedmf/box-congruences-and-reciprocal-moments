module

public import BeyondBox.CrossBase.Main
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Summing the two common-prime ranges
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossLarge


/-- The index starts at zero. In the first case the common prime divides the reduced
second coordinate, and in the other case its square divides the content. -/
def weight (L : ℝ) (e : Bool) (i : ℕ) : ℝ :=
  if e then L * (1 + i) else L^2 + i

theorem weight_ge {L : ℝ} (hL : 1 ≤ L) (e : Bool) (i : ℕ) : 1 ≤ weight L e i := by
  cases e
  · exact (one_le_pow₀ hL).trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
  · exact one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_right (Nat.cast_nonneg i))

theorem shifted {L : ℝ} (hL : 1 ≤ L) (n : ℕ) :
    ∑ i ∈ range n, 1/(L+i)^2 ≤ 2/L - 2/(L+n) := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 1 ≤ L+n := hL.trans (le_add_of_nonneg_right (by positivity))
    have hs : 1/(L+n)^2 ≤ 2/(L+n) - 2/(L+n+1) := by
      field_simp
      linarith
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    linarith

theorem square_sum {L : ℝ} (hL : 1 ≤ L) (e : Bool) (n : ℕ) :
    ∑ i ∈ range n, 1/(weight L e i)^2 ≤ 2/L^2 := by
  cases e
  · exact (shifted (show 1 ≤ L^2 from one_le_pow₀ hL) n).trans
      (sub_le_self _ (by positivity))
  · have h : ∑ i ∈ range n, 1/((1:ℝ)+i)^2 ≤ 2 := by
      refine (shifted le_rfl n).trans ?_
      rw [div_one]
      exact sub_le_self _ (by positivity)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h (sq_nonneg L))
    conv_rhs => rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    change 1 / (L * (1 + (i : ℝ))) ^ 2 = _
    rw [mul_pow, div_eq_mul_inv, mul_inv]
    ring

theorem sum_boxes {Ω : Type*} {L K C R H N : ℝ} {n : ℕ} (e : Bool) (S : ℕ → Finset Ω)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hC : 1 ≤ C) (hR : 0 < R) (hn : (n : ℝ) ≤ C*N)
    (hs : ∀ i ∈ range n, ((S i).card : ℝ) ≤ K * (1 + (C*H / weight L e i)^2/R)) :
    ∑ i ∈ range n, ((S i).card : ℝ) ≤ 2*C^2*K*(N + H^2/(L^2*R)) := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hN : 0 ≤ N := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg n).trans hn) hC'
  calc
    _ ≤ ∑ i ∈ range n, (K + (K*(C*H)^2/R) * (1/(weight L e i)^2)) := by
      refine sum_le_sum fun i hi => (hs i hi).trans_eq ?_
      rw [div_pow]
      ring
    _ = n*K + (K*(C*H)^2/R) * (∑ i ∈ range n, 1/(weight L e i)^2) := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
    _ ≤ (2*C^2*N)*K + (K*(C*H)^2/R)*(2/L^2) := by
      refine add_le_add (mul_le_mul_of_nonneg_right (hn.trans ?_) hK)
        (mul_le_mul_of_nonneg_left (square_sum hL e n) (by positivity))
      exact mul_le_mul_of_nonneg_right (by nlinarith) hN
    _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring

end BeyondBox.CrossLarge
