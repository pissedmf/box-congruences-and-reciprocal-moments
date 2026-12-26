module

public import BeyondBox.Sieve.Truncate

/-!
# Bounding the omitted part by a product with doubled weights
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Sieve

variable {α : Type*} {s : Finset α} {f : α → ℝ}

theorem elementary (hf : ∀ x ∈ s, f x ∈ Set.Icc 0 1) :
    ∏ x ∈ s, (1 - f x) ≤ exp (-(∑ x ∈ s, f x)) := by
  rw [← sum_neg_distrib,exp_sum]
  apply prod_le_prod₀ (fun i hi => sub_nonneg.mpr (hf i hi).2)
  exact fun i _ => by linarith [add_one_le_exp (-f i)]

theorem shifted (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ t ∈ s.powerset, ∏ x ∈ t, (2*f x) ≤ exp (2 * ∑ x ∈ s, f x) := by
  rw [← prod_one_add,mul_sum,exp_sum]
  apply prod_le_prod₀ (fun i hi => by have := hf i hi; positivity)
  exact fun i _ => by rw [add_comm]; exact add_one_le_exp _

theorem remainder (hf : ∀ x ∈ s, 0 ≤ f x) (k : ℕ) :
    first s f k - ∏ x ∈ s, (1 - f x) ≤ exp (2 * ∑ x ∈ s, f x) / 2^k := by
  let g (t : Finset α) := ∏ x ∈ t, -f x
  let t := s.powerset.filter fun u => ¬u.card ≤ k
  have hd : first s f k - ∏ x ∈ s, (1 - f x) = -(∑ u ∈ t, g u) := by
    have h := sum_filter_add_sum_filter_not s.powerset (fun u => u.card ≤ k) g
    have hc : ∏ x ∈ s, (1 - f x) = ∑ u ∈ s.powerset, g u := by
      simp only [sub_eq_add_neg,prod_one_add,g]
    rw [hc,← h]
    exact sub_add_cancel_left _ _
  have he (u) (hu : u ∈ t) : -(g u) * 2^k ≤ ∏ x ∈ u, (2*f x) := by
    obtain ⟨hs,hl⟩ := mem_filter.mp hu
    have h : 0 ≤ ∏ x ∈ u, f x := prod_nonneg fun x hx => hf x (mem_powerset.mp hs hx)
    have ha : |g u| = ∏ x ∈ u, f x := by
      unfold g
      rw [abs_prod]
      exact prod_congr rfl fun _ hi => by rw [abs_neg,abs_of_nonneg (hf _ (mem_powerset.mp hs hi))]
    rw [prod_mul_distrib,prod_const,mul_comm _ (∏ x ∈ u, f x)]
    exact mul_le_mul ((neg_le_abs _).trans_eq ha)
      (pow_le_pow_right₀ (by norm_num) (le_of_not_ge hl)) (by positivity) h
  rw [hd,le_div_iff₀ (by positivity),← sum_neg_distrib,sum_mul]
  refine (sum_le_sum he).trans (le_trans ?_ (shifted hf))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun u hu _ =>
    prod_nonneg fun x hx => mul_nonneg (by norm_num) (hf _ (mem_powerset.mp hu hx))

theorem upper_main (hf : ∀ x ∈ s, f x ∈ Set.Icc 0 1) (k : ℕ)
    (hk : 3 * ∑ x ∈ s, f x ≤ k * log 2) :
    first s f k ≤ 2 * exp (-(∑ x ∈ s, f x)) := by
  have hh := remainder (fun i hi => (hf i hi).1) k
  have hs : exp (2 * ∑ x ∈ s, f x) / 2^k ≤ exp (-(∑ x ∈ s, f x)) := by
    rw [show (2:ℝ)^k = exp (k*log 2) by rw [exp_natCast_mul,exp_log (by norm_num)],
      ← exp_sub,exp_le_exp]
    linarith
  linarith [elementary hf]

end Sieve

end BeyondBox.Pairs
