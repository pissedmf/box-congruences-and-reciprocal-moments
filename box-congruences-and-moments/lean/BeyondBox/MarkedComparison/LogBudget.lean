module

public import BeyondBox.MarkedComparison.EulerFactors
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A logarithmic budget for prime divisors by double counting
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

private theorem count_multiples_lower {p w : ℕ} (hp : 0 < p) (hw : p ≤ w) :
    (w:ℝ) * (p:ℝ)⁻¹ ≤ 2 * (((Icc 1 w).filter (p ∣ ·)).card : ℝ) := by
  have h : (Icc 1 (w/p)).card ≤ ((Icc 1 w).filter (p ∣ ·)).card := by
    apply card_le_card_of_injOn (fun i => i * p)
    · intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hp, (Nat.le_div_iff_mul_le hp).mp hu⟩,
        dvd_mul_left _ _⟩
    · intro a _ b _ he
      exact Nat.eq_of_mul_eq_mul_right hp he
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  have ht : p ≤ w / p * p := Nat.le_mul_of_pos_left p (Nat.div_pos hw hp)
  have hv : w < (w/p + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  rw [add_mul, one_mul] at hv
  have hs := Nat.mul_le_mul_right p h
  rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < p), mul_assoc]
  exact_mod_cast (show w ≤ 2 * (((Icc 1 w).filter (p ∣ ·)).card * p) by omega)

private theorem prime_log_budget {n w : ℕ} (hn : n ∈ Icc 1 w) :
    (∑ p ∈ (small w).filter (· ∣ n), log p) ≤ log w := by
  let T := (small w).filter (· ∣ n)
  have hp : ∀ p ∈ T, p.Prime := fun p h => small_prime p (mem_filter.mp h).1
  have hd : modulus T ∣ n := by
    rw [← Int.natCast_dvd_natCast, modulus_dvd hp]
    exact fun p h => Int.natCast_dvd_natCast.mpr (mem_filter.mp h).2
  have hl := (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2
  have he := log_le_log (by exact_mod_cast modulus_pos hp : (0:ℝ) < modulus T)
    (by exact_mod_cast hl : (modulus T:ℝ) ≤ w)
  rw [modulus,Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)] at he
  exact he

theorem prime_log_sum {w : ℕ} (hw : 0 < w) :
    ∑ p ∈ small w, log p * (p:ℝ)⁻¹ ≤ 2 * log w := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hw : (0:ℝ) < w)
  calc
    _ ≤ 2 * ∑ p ∈ small w, ∑ _n ∈ (Icc 1 w).filter (p ∣ ·), log p := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [sum_const, nsmul_eq_mul]
      have hi := count_multiples_lower (small_prime p hp).pos (small_mem.mp hp).2
      exact (le_of_eq (by ring : (w:ℝ) * (log p * (p:ℝ)⁻¹) =
        (w * (p:ℝ)⁻¹) * log p)).trans
        ((mul_le_mul_of_nonneg_right hi (log_natCast_nonneg p)).trans_eq (by ring))
    _ ≤ _ := by
      simp only [sum_filter]
      rw [sum_comm, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _ ≤ ∑ _n ∈ Icc 1 w, log w := by
          refine sum_le_sum fun n hn => ?_
          simpa only [sum_filter] using prime_log_budget hn
        _ = _ := by rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]

end BeyondBox.MarkedComparison
