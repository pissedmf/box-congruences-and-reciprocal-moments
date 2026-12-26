module

public import BeyondBox.Statistics.Multiples

/-!
# Second moments on the positive integers, including the diagonal
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {X p r : ℕ} {S : Finset ℕ}

theorem mixed (hp : p.Prime) (hr : r.Prime) (X : ℕ) :
    ∑ n ∈ segmentN X, hit n p * hit n r ≤
      (X:ℝ) * (p:ℝ)⁻¹ * (r:ℝ)⁻¹ + if r = p then (X:ℝ) * (p:ℝ)⁻¹ else 0 := by
  by_cases h : r = p
  · subst r
    have hd (n : ℕ) : hit n p * hit n p = hit n p := by unfold hit; split <;> simp
    simp only [ite_true,hd,sum_hit]
    exact (Nat.cast_div_le.trans_eq (div_eq_mul_inv _ _)).trans (le_add_of_nonneg_left
      (by positivity))
  have he (n) : hit n p * hit n r = hit n (p*r) := by
    have hc := (Nat.coprime_primes hp hr).mpr (Ne.symm h)
    have hi : p*r ∣ n ↔ p ∣ n ∧ r ∣ n :=
      ⟨fun hh => ⟨dvd_of_mul_right_dvd hh,dvd_of_mul_left_dvd hh⟩,
       fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
    simp only [hit,hi]; split_ifs <;> grind
  simp only [he,sum_hit,ite_eq_right h,add_zero]
  refine Nat.cast_div_le.trans_eq ?_
  rw [Nat.cast_mul,div_eq_mul_inv,mul_inv,mul_assoc]

theorem second (hp : ∀ p ∈ S, Nat.Prime p) (X : ℕ) :
    ∑ n ∈ segmentN X, (distinct S n)^2 ≤ X * mass S ^ 2 + X * mass S := by
  have he (n) (hn : n ∈ segmentN X) : (distinct S n)^2 =
      ∑ p ∈ S, ∑ r ∈ S, hit n p * hit n r := by
    rw [distinct_sum hp (show 0 < n from (mem_Icc.mp hn).1).ne',sq,sum_mul]
    simp only [mul_sum]
  rw [sum_congr rfl he,sum_comm]
  have hh (p) (h : p ∈ S) : ∑ n ∈ segmentN X, ∑ r ∈ S, hit n p * hit n r ≤
      (X:ℝ) * (p:ℝ)⁻¹ * mass S + (X:ℝ) * (p:ℝ)⁻¹ := by
    rw [sum_comm]
    refine (sum_le_sum fun r hr => mixed (hp p h) (hp r hr) X).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,sum_ite_eq',ite_eq_left h]
    rfl
  refine (sum_le_sum hh).trans_eq ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum,mass,sq,mul_assoc]

theorem variance (hp : ∀ p ∈ S, Nat.Prime p) (hx : S.card ≤ X) :
    ∑ n ∈ segmentN X, (distinct S n - mass S)^2 ≤ 3 * X * mass S := by
  have hm : 0 ≤ mass S := sum_nonneg fun _ _ => by positivity
  have hh := first_lower hp X
  have hc : (S.card:ℝ) ≤ X := by exact_mod_cast hx
  have ha := mul_le_mul_of_nonneg_right
    ((sub_le_sub_left hc ((X:ℝ) * mass S)).trans hh) hm
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,segment_card,
    ← sum_mul,← mul_sum]
  nlinarith [second hp X]

end Size

end BeyondBox.Pairs
