module

public import BeyondBox.ProgressionShift.Base

/-!
# Balancing the boundary, denominator and energy losses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

/-- Growth of the small box suffices to absorb the zero denominator separately. -/
theorem zero_cost {P N B Y η ω θ : ℝ} {r : ℕ}
    (hp : 1 ≤ P) (hn : P^(1/4 + θ) ≤ N) (hb : N ≤ B * Y * P^(η * r))
    (hs : ω + η * r ≤ 1/4 + θ) : P^ω ≤ B * Y := by
  have hp' : 0 < P := by linarith
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp' (η * r))
  rw [← Real.rpow_add hp']
  exact (Real.rpow_le_rpow_of_exponent_le hp hs).trans (hn.trans hb)

/-- The two energy terms have the same upper bound after a common rescaling.
The second term covers large progressions without splitting them into pieces. -/
private theorem two_terms {P N S θ : ℝ}
    (hp : 1 ≤ P) (hn : P^(1/4 + θ) ≤ N) (hs : 0 ≤ S) (hsn : S ≤ 2 * N)
    (ht : θ ≤ 1/4) :
    (S^2 + S^4 / P) * P^(1/2 + 2*θ) ≤ 20 * N^4 := by
  have hp' : 0 < P := by linarith
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have he : P^(1/2 + 2*θ) ≤ N^2 := by
    rw [show 1/2 + 2*θ = (1/4 + θ) * (↑(2:ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hp'.le]
    exact pow_le_pow_left₀ (by positivity) hn 2
  have hf : P^(1/2 + 2*θ) ≤ P :=
    (Real.rpow_le_rpow_of_exponent_le hp (show 1/2 + 2*θ ≤ 1 by linarith)).trans_eq
      (Real.rpow_one P)
  calc
    _ ≤ ((2*N)^2 + (2*N)^4 / P) * P^(1/2 + 2*θ) := by gcongr
    _ ≤ (2*N)^2 * N^2 + (2*N)^4 / P * P := by rw [add_mul]; gcongr
    _ = _ := by rw [div_mul_cancel₀ _ hp'.ne']; ring

theorem energy_cost {P N B S Y L E η ω θ : ℝ} {r k : ℕ}
    (hp : 1 ≤ P) (hn : P^(1/4 + θ) ≤ N) (hb : N ≤ B * Y * P^(η * r))
    (hs : 0 ≤ S) (hsn : S ≤ 2 * N) (hsp : S ≤ P) (ht : θ ≤ 1/4)
    (hL : 0 ≤ L) (he : E ≤ L * S^η * (S^2 + S^4 / P))
    (hη : 0 < η) (hc : η + ω * (↑(2*k) : ℝ) + η * r * 2 ≤ 2*θ) :
    E * P^(1/2 : ℝ) * (P^ω)^(2*k) ≤ (20 * L * Y^2) * (B * N)^2 := by
  have hp' : 0 < P := by linarith
  have hn' : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hw : P^η * P^(1/2 : ℝ) * (P^ω)^(2*k) * (P^(η * r))^2 ≤ P^(1/2 + 2*θ) := by
    rw [← Real.rpow_mul_natCast hp'.le, ← Real.rpow_mul_natCast hp'.le,
      ← Real.rpow_add hp', ← Real.rpow_add hp', ← Real.rpow_add hp']
    apply Real.rpow_le_rpow_of_exponent_le hp
    push_cast at hc ⊢
    linarith
  have hx : N^4 ≤ (B * Y * P^(η * r))^2 * N^2 := by
    rw [show N^4 = N^2 * N^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn'.le hb 2) (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0 < (P^(η * r))^2 by positivity)
  calc
    _ ≤ L * P^η * (S^2 + S^4 / P) * P^(1/2 : ℝ) * (P^ω)^(2*k) * (P^(η * r))^2 := by
      have he' := he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hsp hη.le) hL) (by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he' (by positivity)) (by positivity)) (by positivity)
    _ = L * ((S^2 + S^4 / P) * (P^η * P^(1/2 : ℝ) * (P^ω)^(2*k) * (P^(η * r))^2)) := by ring
    _ ≤ L * ((S^2 + S^4 / P) * P^(1/2 + 2*θ)) := by gcongr
    _ ≤ L * (20 * N^4) := mul_le_mul_of_nonneg_left (two_terms hp hn hs hsn ht) hL
    _ ≤ L * (20 * ((B * Y * P^(η * r))^2 * N^2)) := by gcongr
    _ = _ := by ring

theorem complete_cost {P U C : ℝ} {k : ℕ}
    (hp : 0 < P) (hu : 0 < U) (hc : 0 ≤ C) (hk : P^(1/2 : ℝ) ≤ U^k) :
    C * (P * U^k + P^(1/2 : ℝ) * U^(2*k)) ≤
      2 * C * P^(1/2 : ℝ) * U^(2*k) := by
  have he : P^(1/2 : ℝ) * P^(1/2 : ℝ) = P := by
    rw [← Real.rpow_add hp, show (1:ℝ)/2 + 1/2 = 1 by norm_num, Real.rpow_one]
  have hf : P * U^k ≤ P^(1/2 : ℝ) * U^(2*k) := calc
    _ = P^(1/2 : ℝ) * P^(1/2 : ℝ) * U^k := by rw [he]
    _ ≤ P^(1/2 : ℝ) * U^k * U^k := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_add, two_mul]
  linarith [mul_le_mul_of_nonneg_left hf hc]

end BeyondBox.ProgressionShift
