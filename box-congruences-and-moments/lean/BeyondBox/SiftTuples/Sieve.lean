module

public import BeyondBox.SiftTuples.Residues
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The two-residue Brun estimate with explicit dependence on the truncation order
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

private theorem short_geom {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (∑ k ∈ range (j + 1), x ^ k) ≤ (1 + x) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, pow_succ, pow_succ, mul_add, mul_one]
    exact add_le_add ih (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hx (le_add_of_nonneg_left zero_le_one) j) hx)

/-- Cost of at most `r` lifts per local condition. -/
theorem truncation_cost {ι : Type*} (P : Finset ι) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    (∑ T ∈ P.powerset.filter (fun T => T.card ≤ j), r ^ T.card)
      ≤ (1 + r * P.card) ^ j := by
  rw [sum_filter, sum_powerset]
  let K := (range (P.card + 1)).filter fun k => k ≤ j
  calc
    _ = ∑ k ∈ K, (P.card.choose k : ℝ) * r ^ k := by
      unfold K
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_powersetCard k P (fun n => if n ≤ j then r ^ n else 0), nsmul_eq_mul]
      split <;> simp
    _ ≤ ∑ k ∈ K, (r * P.card) ^ k := by
      refine sum_le_sum fun k _ => ?_
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.choose_le_pow P.card k)
        (pow_nonneg hr _)
    _ ≤ ∑ k ∈ range (j + 1), (r * P.card) ^ k :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ hk => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hk).2))
        (fun _ _ _ => by positivity)
    _ ≤ _ := short_geom (by positivity) j

/-- Every intersection of residue tests is counted with error at most two per lift. -/
theorem intersection_bound {a b : ℕ} (hab : a ≤ b)
    (T : Finset ℕ) (R : ∀ p, Finset (ZMod p)) (hp : ∀ p ∈ T, Nat.Prime p) :
    |(((Ico a b).filter fun n : ℕ => ∀ p ∈ T, (n : ZMod p) ∈ R p).card : ℝ) -
      (b - (a : ℝ)) * ∏ p ∈ T, ((R p).card / (p : ℝ))| ≤
    2 * ∏ p ∈ T, ((R p).card : ℝ) := by
  obtain ⟨S, hc, hs⟩ := pack_classes T R hp
  have hm : 0 < ∏ p ∈ T, p := prod_pos fun p h => (hp p h).pos
  let : NeZero (∏ p ∈ T, p) := ⟨hm.ne'⟩
  have h := residues_interval hab (∏ p ∈ T, p) S
  simp_rw [hs, hc, Nat.cast_prod] at h
  rw [prod_div_distrib]
  exact h

/-- The Brun error for a sieve with `c` local residue classes at most. -/
def brunError (c H z mass : ℝ) (j : ℕ) : ℝ :=
  2 * (1 + c * z) ^ j + H * (mass ^ j / j.factorial)

/-- Interval sieve, valid also for arbitrary unions of `c` or fewer residue classes. -/
theorem interval_brun {a b : ℕ} (hab : a ≤ b)
    (P : Finset ℕ) (R : ∀ p, Finset (ZMod p)) (hp : ∀ p ∈ P, Nat.Prime p)
    {c : ℝ} (hc : 0 ≤ c) (hr : ∀ p ∈ P, ((R p).card : ℝ) ≤ c) (j : ℕ) :
    |(((Ico a b).filter fun n : ℕ => ∀ p ∈ P, (n : ZMod p) ∉ R p).card : ℝ) -
      (b - (a : ℝ)) * ∏ p ∈ P, (1 - (R p).card / (p : ℝ))| ≤
    brunError c (b - (a : ℝ)) P.card (∑ p ∈ P, (R p).card / (p : ℝ)) j := by
  have hρ : ∀ p ∈ P, (R p).card / (p : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    intro p h
    let : NeZero p := ⟨(hp p h).ne_zero⟩
    have hx : (0 : ℝ) < p := by exact_mod_cast (hp p h).pos
    refine ⟨by positivity, (div_le_one hx).mpr ?_⟩
    exact_mod_cast (card_le_univ (R p)).trans_eq (ZMod.card p)
  have hH : 0 ≤ b - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
  unfold brunError
  have h := brun (Ico a b) P (fun p (n : ℕ) => (n : ZMod p) ∈ R p)
    (fun p => (R p).card / (p : ℝ)) _ j hρ hH
  refine le_trans ?_ (le_trans h (add_le_add ?_ le_rfl))
  · exact le_of_eq (by congr 9)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (truncation_cost P hc j) (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun T ht => ?_
  have hT := mem_powerset.mp (mem_filter.mp ht).1
  refine le_trans ?_ ((intersection_bound hab T R (fun p h => hp p (hT h))).trans ?_)
  · exact le_of_eq (by congr 9)
  rw [← prod_const]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => by positivity) (fun p h => hr p (hT h))) (by norm_num)

end BeyondBox.SiftTuples
