module

public import BeyondBox.DivisorPoisson.Pressure
public import BeyondBox.DivisorPoisson.Pattern

/-!
# The loss from all omitted and deficient blocks
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real

namespace Rates

variable {r J : ℕ} {b C : ℝ} (p : Rates r b C)

theorem retained_cost (hJ : p.m+24 ≤ J)
    {s : Finset (Fin J)} (hs : s.card * (p.m+24) ≤ J)
    (c : Fin J → ℕ) (hc : ∀ j, c j ≤ p.m) :
    (∑ j, c j) + 20 * J ≤ ∑ j ∈ p.active J \ s, (c j + 24) := by
  let u := p.active J \ s
  have hsub : univ \ u ⊆ (univ \ p.active J) ∪ s := by
    intro j hj
    simp only [u,mem_sdiff,mem_union,mem_univ,true_and,not_and,not_not] at hj ⊢
    exact or_iff_not_imp_left.mpr (fun h => hj (not_not.mp h))
  have hcard : (univ \ u).card * (p.m+24) ≤ 3*J := by
    refine (Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))).trans ?_
    rw [add_mul]
    have hh := p.inactive_card hJ
    omega
  have hbad : (∑ j ∈ univ \ u, (c j + 24)) ≤ 3*J := by
    refine (sum_le_sum (fun j _ => Nat.add_le_add_right (hc j) 24)).trans ?_
    rw [sum_const, smul_eq_mul]
    exact hcard
  have he : (∑ j ∈ univ \ u, (c j + 24)) + (∑ j ∈ u, (c j + 24)) =
      (∑ j, c j) + J*24 := by
    rw [sum_sdiff (subset_univ u), sum_add_distrib, sum_const, smul_eq_mul,
      card_univ, Fintype.card_fin]
  change _ ≤ ∑ j ∈ u, (c j + 24)
  omega

theorem retained_product (hJ : p.m+24 ≤ J)
    {s : Finset (Fin J)} (hs : s.card * (p.m+24) ≤ J)
    (c : Fin J → ℕ) (hc : ∀ j, c j ≤ p.m) :
    (∏ j ∈ p.active J \ s, p.decay (c j) ^ p.d) ≤
      exp (-(p.A * (((∑ j, c j : ℕ):ℝ) + 20*J))) := by
  have hh : ((∑ j, c j : ℕ):ℝ) + 20*J ≤ ∑ j ∈ p.active J \ s, ((c j:ℝ)+24) := by
    exact_mod_cast p.retained_cost hJ hs c hc
  have he (j : Fin J) : p.decay (c j) ^ p.d = exp (-p.A * ((c j:ℝ)+24)) := by
    rw [decay, ← exp_natCast_mul, A]
    congr 1
    ring
  simp_rw [he]
  rw [← exp_sum, ← mul_sum, exp_le_exp, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hh p.Apos.le)

end Rates

end BeyondBox.DivisorPoisson
