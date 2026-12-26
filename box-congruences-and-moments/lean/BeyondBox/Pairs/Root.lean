module

public import BeyondBox.Pairs.Moment

/-!
# Passing from a sixteenth moment to a mean and extracting the power saving
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {α : Type*} [Fintype α]

namespace Law

variable (L : Law α)

theorem square (f : α → ℝ) : L.avg f ^ 2 ≤ L.avg fun w => f w ^ 2 := by
  have h (w) : 2 * L.avg f * f w ≤ f w ^ 2 + L.avg f ^ 2 := by
    nlinarith [sq_nonneg (f w - L.avg f)]
  have ha := L.mono h
  have hb : L.avg (fun w => f w ^ 2 + L.avg f ^ 2) =
      L.avg (fun w => f w ^ 2) + L.avg f ^ 2 := by
    simp only [avg,mul_add,sum_add_distrib]
    rw [← sum_mul,L.total,one_mul]
  rw [mul,hb] at ha
  nlinarith

theorem twice {f : α → ℝ} {d : ℕ} (h : L.avg f ^ d ≤ L.avg fun x => f x ^ d)
    (hd : Even d) : L.avg f ^ (d*2) ≤ L.avg fun x => f x ^ (d*2) := by
  simp only [pow_mul]
  exact (pow_le_pow_left₀ (hd.pow_nonneg _) h 2).trans (L.square _)

theorem sixteenth (f : α → ℝ) : L.avg f ^ 16 ≤ L.avg fun w => f w ^ 16 :=
  L.twice (L.twice (L.twice (L.square f) (by decide)) (by decide)) (by decide)

end Law

def majorant (n : ℕ) (C : ℝ) := 1 + 20 * 5^15 * C^16 * casesOf n

theorem majorant_ge (n : ℕ) (C : ℝ) : 1 ≤ majorant n C := by
  have := cases_pos n
  unfold majorant
  exact le_add_of_nonneg_right (by positivity)

theorem exponent {q b : ℝ} {n : ℕ} (hq : 0 ≤ q) (hb : 0 ≤ b)
    (hn : 9997 ≤ b + n) :
    exp (q*(1-b))^32 * exp (-16.15*q*n) ≤ exp (-10080*q)^16 := by
  rw [← exp_ofNat_mul,← exp_ofNat_mul,← exp_add,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hn hq]

theorem shrink {n : ℕ} {B : Band n} {P b C : ℝ} (hp : 0 < P)
    (hh : B.H = P * exp (B.q*(1-b))) (hb : 0 ≤ b) (hn : 9997 ≤ b + n) :
    20*B.H * ((C*B.H/P^2)^16 * (casesOf n * B.cost)) ≤
      (majorant n C * exp (-10080*B.q))^16 := by
  have he := exponent B.pos hb hn
  have hj : 20 * 5^15 * C^16 * casesOf n ≤ majorant n C ^ 16 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ (majorant_ge n C) (by decide))
  rw [mul_pow]
  refine le_trans (b := (20 * 5^15 * C^16 * casesOf n) *
    (exp (B.q*(1-b))^32 * exp (-16.15*B.q*n))) ?_ ?_
  · rw [Band.cost,hh]
    field_simp
    exact le_of_eq (by ring)
  · have := cases_pos n
    exact mul_le_mul hj he (by positivity) (by positivity)

end BeyondBox.Pairs
