module

public import BeyondBox.Endpoint.Factor

/-!
# A fourth power bound for the inverse square-root divisor sum
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

def overhead (n : ℕ) := ∏ p ∈ n.primeFactors, loss p

theorem overhead_nn (n : ℕ) : 0 ≤ overhead n :=
  prod_nonneg fun p _ => zero_le_one.trans (loss_one p)

theorem fourth (n : ℕ) : inverse n ^ 4 ≤ overhead n * g n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp [inverse,g]
  | one => simp [inverse,g,overhead,weight]
  | prime_pow p n hp hn =>
    rw [overhead,Nat.primeFactors_prime_pow hn.ne' hp,prod_singleton]
    exact local_bound hp hn
  | coprime a b ha hb hh ia ib =>
    have ha' : a ≠ 0 := by omega
    have hb' : b ≠ 0 := by omega
    have he : overhead (a*b) = overhead a * overhead b := by
      rw [overhead,Nat.primeFactors_mul ha' hb',prod_union hh.disjoint_primeFactors]
      rfl
    rw [inv_mul hh,mul_pow,gmul hh,he,mul_mul_mul_comm (overhead a)]
    exact mul_le_mul ia ib (by positivity) (mul_nonneg (overhead_nn _) (gnn _))

def fixed : ℝ := 256^121

theorem fixed_pos : 0 < fixed := by unfold fixed; positivity

theorem global (n : ℕ) : inverse n ^ 4 ≤ fixed * g n := by
  refine (fourth n).trans (mul_le_mul_of_nonneg_right ?_ (gnn n))
  have he : overhead n = ∏ _ ∈ n.primeFactors.filter (fun p => p < 121), (256:ℝ) := by
    rw [overhead,prod_filter]; rfl
  have hu : n.primeFactors.filter (fun p => p < 121) ⊆ range 121 :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hh := card_le_card hu
  rw [card_range] at hh
  rw [he,prod_const,fixed]
  exact pow_le_pow_right₀ (by norm_num) hh

def small (q : ℕ) (K : ℝ) := q.divisors.filter (fun d : ℕ => d ≤ K*g q)

theorem rankin (q : ℕ) (K : ℝ) :
    ((small q K).card:ℝ) ≤ √(K * g q) * inverse q := by
  have hi (d : ℕ) (hd : d ∈ small q K) : 1 ≤ √(K*g q) * (√(d:ℝ))⁻¹ := by
    obtain ⟨hd,hu⟩ := mem_filter.mp hd
    have hp := Nat.pos_of_mem_divisors hd
    rw [← div_eq_mul_inv,one_le_div (by positivity)]
    exact sqrt_le_sqrt hu
  have hh := sum_le_sum hi
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
    (sqrt_nonneg _))

end Endpoint

end BeyondBox.Pairs
