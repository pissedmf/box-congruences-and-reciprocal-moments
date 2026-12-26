module

public import BeyondBox.Specialization.Logs

/-!
# Bounding the contribution of small and exceptional primes

Comparison with valuations of Y! replaces the prime sum estimate.
The only prime number theory used is Legendre's factorial formula.
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.Specialization

variable {p Y L U : ℕ}

theorem factorial_lower (hp : p.Prime) (hy : p ≤ Y) :
    Y ≤ 2 * p * Y.factorial.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, ← multiplicity_mul_div_factorial Y,
    multiplicity_factorial_mul]
  have hd := Nat.mod_add_div Y p
  have hm := Nat.mod_lt Y hp.pos
  have hf := Nat.mul_le_mul_left p (Nat.one_le_div_iff hp.pos |>.mpr hy)
  rw [Nat.mul_one] at hf
  nlinarith [Nat.zero_le (p * multiplicity p (Y / p).factorial)]

theorem factorial_upper (p L : ℕ) :
    (p - 1) * L.factorial.factorization p ≤ L := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp]
    rcases L.eq_zero_or_pos with h|h
    · simp [h]
    exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p h.ne').le
  simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem small_factorial (hp : p ≤ Y) (L : ℕ) :
    (Y : ℝ) * weight p L.factorial ≤ 4 * L * weight p Y.factorial := by
  by_cases h : p.Prime
  · have hp2 : p ≤ 2 * (p-1) := by have := h.two_le; omega
    have hx : Y * L.factorial.factorization p ≤ 4 * L * Y.factorial.factorization p := by
      calc
        _ ≤ 2*(2*(p-1)) * Y.factorial.factorization p * L.factorial.factorization p :=
            Nat.mul_le_mul_right _ ((factorial_lower h hp).trans
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp2)))
        _ = 4 * ((p-1) * L.factorial.factorization p) * Y.factorial.factorization p := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (factorial_upper p L))
    unfold weight
    rw [← mul_assoc, ← mul_assoc (4 * (L : ℝ))]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (log_nn _)
  simp [weight,Nat.factorization_eq_zero_of_not_prime _ h]

theorem small_sum (S : Finset ℕ) (hs : ∀ p ∈ S, p ≤ Y) (L : ℕ) :
    ∑ p ∈ S, weight p L.factorial ≤ 4 * L * Real.log Y := by
  rcases Y.eq_zero_or_pos with h|h
  · have hh (p : ℕ) (hp : p ∈ S) : weight p L.factorial = 0 := by
      have he : p = 0 := Nat.eq_zero_of_le_zero ((hs p hp).trans_eq h)
      simp [he,weight]
    simp [sum_eq_zero hh, h]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr h)
  rw [mul_sum]
  refine (sum_le_sum (fun p hp => small_factorial (hs p hp) L)).trans ?_
  rw [← mul_sum]
  have hu := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos Y))
    (show (Y.factorial : ℝ) ≤ (Y : ℝ)^Y by exact_mod_cast Nat.factorial_le_pow Y)
  rw [Real.log_pow] at hu
  exact (mul_le_mul_of_nonneg_left
    ((log_upper (Nat.factorial_ne_zero Y) S).trans hu) (by positivity : 0 ≤ 4 * (L : ℝ))).trans_eq
      (by ring)

theorem large_sum (S : Finset ℕ) (hs : ∀ p ∈ S, Y < p ∧ p ≤ U) (L : ℕ) :
    (Y : ℝ) * ∑ p ∈ S, weight p L.factorial ≤ (S.card : ℝ) * (L * Real.log U) := by
  rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hy,hu⟩ := hs p hp
  have hh : Y * L.factorial.factorization p ≤ L :=
    (Nat.mul_le_mul_right _ (by omega : Y ≤ p - 1)).trans (factorial_upper p L)
  rw [weight, ← mul_assoc]
  exact mul_le_mul (by exact_mod_cast hh)
    (Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < p)) (Nat.cast_le.mpr hu))
    (log_nn p) (Nat.cast_nonneg _)

end BeyondBox.Specialization
