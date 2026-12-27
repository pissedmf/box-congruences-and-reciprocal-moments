module

public import BeyondBox.DigitMatrix.Product
public import Mathlib.Analysis.Real.Sqrt

/-!
# Single-site comparison scores
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D]

/-- Compare the current weighted digit to an independent replacement. -/
def compareSign (u v : ℝ) : ℝ := if u < v then 1 else if v < u then -1 else 0

theorem compareSign_swap (u v : ℝ) : compareSign v u = -compareSign u v := by
  rcases lt_trichotomy u v with h | rfl | h
  · simp [compareSign, h, h.not_gt]
  · simp [compareSign]
  · simp [compareSign, h, h.not_gt]

theorem compareSign_abs (u v : ℝ) : |compareSign u v| ≤ 1 := by
  unfold compareSign
  split_ifs <;> simp

/-- The expected comparison with a fresh digit of the same law. -/
def score (p a : D → ℝ) (d : D) : ℝ := ∑ e, p e * compareSign (a d) (a e)

theorem score_abs (p a : D → ℝ) (hp : ∀ d, 0 ≤ p d) (ht : ∑ d, p d = 1) (d : D) :
    |score p a d| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans ht.le)
  intro e _
  rw [abs_mul, abs_of_nonneg (hp e)]
  exact mul_le_of_le_one_right (hp e) (compareSign_abs _ _)

theorem score_centered (p a : D → ℝ) : ∑ d, p d * score p a d = 0 := by
  suffices h : (∑ d, p d * score p a d) = - ∑ d, p d * score p a d by linarith
  simp only [score, mul_sum, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [compareSign_swap (a i) (a j)]
  ring

/-- Left, middle and right plateaux of the interval test. -/
def plateau (u v t : ℝ) : ℝ := if t < u then 1 else if v < t then -1 else 0

theorem plateau_abs (u v t : ℝ) : |plateau u v t| ≤ 1 := by
  unfold plateau
  split_ifs <;> simp

theorem plateau_order (u v x y : ℝ) (h : x ≤ y) : plateau u v y ≤ plateau u v x := by
  unfold plateau
  split_ifs <;> linarith

/-- Moving a distance larger than the interval width from a point in the
interval changes the plateau value by one. -/
theorem plateau_step (u v x y : ℝ) (h : v - u < |x - y|) :
    (if u ≤ x ∧ x ≤ v then (1 : ℝ) else 0) ≤
    compareSign x y * (plateau u v x - plateau u v y) := by
  by_cases hx : u ≤ x ∧ x ≤ v
  · rw [ite_eq_left hx]
    rcases lt_abs.mp h with h | h
    · have hy : y < u := by linarith
      have hy' : y < x := by linarith
      simp [plateau, compareSign, hx.1.not_gt, hx.2.not_gt, hy, hy', hy'.not_gt]
    · have hy : v < y := by linarith
      have hy' : x < y := by linarith
      have hy'' : u ≤ y := by linarith
      simp [plateau, compareSign, hx.1.not_gt, hx.2.not_gt, hy, hy', hy''.not_gt]
  rw [ite_eq_right hx]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · simp only [compareSign, hxy, ite_true, one_mul]
    exact sub_nonneg.mpr (plateau_order u v x y hxy.le)
  · simp
  · simp only [compareSign, hxy, hxy.not_gt, ite_false, ite_true, neg_one_mul]
    exact neg_nonneg.mpr (sub_nonpos.mpr (plateau_order u v y x hxy.le))

variable {m : ℕ}

/-- Products of bounded, centered independent scores have vanishing mixed terms. -/
private theorem mixed_zero (q g : Fin m → D → ℝ)
    (ht : ∀ i, ∑ d, q i d = 1) (hg : ∀ i, ∑ d, q i d * g i d = 0)
    (i j : Fin m) (hij : j ≠ i) :
    (∑ x : Fin m → D, (∏ k, q k (x k)) * (g i (x i) * g j (x j))) = 0 := by
  rw [resample q i (ht i) (fun x => g i (x i) * g j (x j))]
  simp only [update_self, update_of_ne hij, ← mul_assoc, ← sum_mul, hg, zero_mul,
    mul_zero, sum_const_zero]

private theorem second_moment (q g : Fin m → D → ℝ)
    (hq : ∀ i d, 0 ≤ q i d) (ht : ∀ i, ∑ d, q i d = 1)
    (hg : ∀ i, ∑ d, q i d * g i d = 0) (hb : ∀ i d, |g i d| ≤ 1) :
    (∑ x : Fin m → D, (∏ k, q k (x k)) * (∑ i, g i (x i)) ^ 2) ≤ (m : ℝ) := by
  have hm : (∑ x : Fin m → D, ∏ k, q k (x k)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [ht]
  have hh (i : Fin m) :
      (∑ x : Fin m → D, (∏ k, q k (x k)) * (g i (x i) * (∑ j, g j (x j)))) ≤ 1 := by
    simp_rw [mul_sum]
    rw [sum_comm, sum_eq_single i]
    · refine le_trans (b := ∑ x : Fin m → D, ∏ k, q k (x k)) ?_ hm.le
      apply sum_le_sum
      intro x _
      exact mul_le_of_le_one_right (prod_nonneg fun k _ => hq k (x k))
        (by simpa [sq] using sq_le_sq.mpr (by simpa using hb i (x i) : |g i (x i)| ≤ |(1 : ℝ)|))
    · exact fun j _ hji => mixed_zero q g ht hg i j hji
    · simp
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  have h := sum_le_sum (s := univ) (fun i _ => hh i)
  simpa only [mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h

/-- The covariance of any bounded test with a sum of independent centered scores. -/
theorem covariance_le (q g : Fin m → D → ℝ) (F : (Fin m → D) → ℝ)
    (hq : ∀ i d, 0 ≤ q i d) (ht : ∀ i, ∑ d, q i d = 1)
    (hg : ∀ i, ∑ d, q i d * g i d = 0) (hb : ∀ i d, |g i d| ≤ 1)
    (hF : ∀ x, |F x| ≤ 1) :
    (∑ x : Fin m → D, (∏ k, q k (x k)) * (F x * ∑ i, g i (x i))) ≤ Real.sqrt m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  have hmass : (∑ x : Fin m → D, ∏ k, q k (x k)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [ht]
  have hvar := second_moment q g hq ht hg hb
  have hs : (Real.sqrt m)^2 = m := Real.sq_sqrt (by positivity)
  have hp (x : Fin m → D) (t : ℝ) : 2 * Real.sqrt m * (F x * t) ≤ m + t^2 := by
    have h : (F x)^2 ≤ 1 := by
      simpa using sq_le_sq.mpr (by simpa using hF x : |F x| ≤ |(1 : ℝ)|)
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (Real.sqrt m))
    nlinarith [sq_nonneg (Real.sqrt m * F x - t)]
  apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt m by positivity)
  calc
    _ ≤ ∑ x : Fin m → D, (∏ k, q k (x k)) * ((m : ℝ) + (∑ i, g i (x i))^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hp _ _) (prod_nonneg fun k _ => hq k (x k))
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hmass]
      linarith

end BeyondBox.DigitMatrix
