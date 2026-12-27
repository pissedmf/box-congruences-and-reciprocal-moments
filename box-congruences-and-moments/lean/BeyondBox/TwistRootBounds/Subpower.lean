module

public import BeyondBox.TwistFrames.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Products of uniformly bounded local root counts
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistRootBounds

/-- Each sufficiently large prime pays for its local factor.
The finitely many remaining primes cost a global constant. -/
theorem subpower {L ε : ℝ} (hl : 1 ≤ L) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℕ, 0 < u →
      (∏ _p ∈ u.primeFactors, L) ≤ C * (u : ℝ) ^ ε := by
  obtain ⟨N, hn⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L)
  have hl' : 0 < L := one_pos.trans_le hl
  refine ⟨L ^ N, by positivity, ?_⟩
  intro u hu
  have hc : (u.primeFactors.filter (· < N)).card ≤ N := by
    have hs : u.primeFactors.filter (· < N) ⊆ range N :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card hs
  have hprod : (∏ p ∈ u.primeFactors, (p : ℝ)) ≤ (u : ℝ) := by
    simpa only [Nat.cast_prod] using
      (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd u))
  calc
    _ ≤ ∏ p ∈ u.primeFactors, (if p < N then L else 1) * (p : ℝ) ^ ε := by
      apply Finset.prod_le_prod₀ (fun _ _ => hl'.le)
      intro p hp
      split
      · have h1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
        exact le_mul_of_one_le_right hl'.le (Real.one_le_rpow h1 he.le)
      · rename_i h
        rw [one_mul]
        exact hn p (le_of_not_gt h)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, prod_const,
        Real.finsetProd_rpow _ (fun p : ℕ => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _)]
      have hp : 0 ≤ (∏ p ∈ u.primeFactors, (p : ℝ)) := prod_nonneg fun _ _ => Nat.cast_nonneg _
      exact mul_le_mul (pow_le_pow_right₀ hl hc) (Real.rpow_le_rpow hp hprod he.le)
        (Real.rpow_nonneg hp _) (by positivity)

end BeyondBox.TwistRootBounds
