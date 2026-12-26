module

public import BeyondBox.Primitive.Transfer
public import BeyondBox.Arc.Window

/-!
# An elementary pointwise divisor bound
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

theorem local_cost {p : ℕ} (hp : Nat.Prime p) (a : ℕ)
    (h : 0 < δ) (hl : δ ≤ 1) :
    log ((a:ℝ)+1) ≤ δ*(a*log p) +
      (if p ≤ ⌊exp (1/δ)⌋₊ then log (2/δ) else 0) := by
  have hu : (1:ℝ)/2 ≤ log p :=
    (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9]).trans
      (log_le_log (by norm_num) (by exact_mod_cast hp.two_le))
  split
  · have ht := log_le_sub_one_of_pos
      (show 0 < ((a:ℝ)+1)/(2/δ) by positivity)
    rw [log_div (by positivity) (by positivity),div_div_eq_mul_div] at ht
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ δ*a by positivity)]
  · rename_i ht
    have hq : exp (1/δ) ≤ (p:ℝ) := le_of_not_ge (fun e => ht (Nat.le_floor e))
    have hh := (div_le_iff₀ h).mp (le_log_iff_exp_le (by exact_mod_cast hp.pos) |>.mpr hq)
    nlinarith [log_le_sub_one_of_pos (show 0 < (a:ℝ)+1 by positivity)]

def cost (δ : ℝ) := exp (⌊exp (1/δ)⌋₊ * log (2/δ))

theorem pointwise {n : ℕ} (hn : 0 < n) (h : 0 < δ) (hl : δ ≤ 1) :
    (n.divisors.card:ℝ) ≤ cost δ * exp (δ * log n) := by
  have he : log n = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p := by
    conv => lhs; rw [Nat.prod_primeFactors_pow_factorization hn.ne',Nat.cast_prod,
      log_prod (fun p hp => by exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    simp only [Nat.cast_pow,log_pow]
  have hg := sum_le_sum (s := n.primeFactors) fun p hp =>
    local_cost (Nat.prime_of_mem_primeFactors hp) (n.factorization p) h hl
  rw [sum_add_distrib,← Finset.mul_sum,← he,← sum_filter,sum_const,nsmul_eq_mul] at hg
  have hi : (n.primeFactors.filter (fun p => p ≤ ⌊exp (1/δ)⌋₊)) ⊆
      Icc 1 ⌊exp (1/δ)⌋₊ := fun p hp => by
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,ht⟩
  have hb := card_le_card hi
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,cost,← exp_add,
    ← log_le_iff_le_exp (prod_pos (fun _ _ => by positivity)),
    log_prod (fun _ _ => by positivity)]
  push_cast
  have hm := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb)
    (log_nonneg ((one_le_div h).mpr (by linarith : δ ≤ 2)))
  exact hg.trans (by linarith)

end Tail

end BeyondBox.Pairs
