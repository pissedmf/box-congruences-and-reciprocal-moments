module

public import BeyondBox.MarkedComparison.Weights
public import BeyondBox.MarkedComparison.Brun

/-!
# Uniform discrepancy on one interval of designated primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- The exact finite error for replacing the sieve by the local Euler factors. -/
def sieveError (P S : Finset ℕ) (d : ℕ) (s : ℤ) (j w : ℕ) : ℝ :=
  cramer S * (progressionError P d s (w ^ j) + omitted P S d s j)

theorem sieveError_nonneg (P S : Finset ℕ) (d : ℕ) (s : ℤ) (j w : ℕ)
    (hs : ∀ q ∈ S, q.Prime) : 0 ≤ sieveError P S d s j w :=
  mul_nonneg (cramer_nonneg hs)
    (add_nonneg (progressionError_nonneg _ _ _ _) (omitted_nonneg _ _ _ _ _ hs))

theorem sift_to_finite {P S : Finset ℕ} {s : ℤ} (d j : ℕ)
    {w : ℕ} (hs : ∀ q ∈ S, q.Prime) (hw : 1 ≤ w) (hbound : ∀ q ∈ S, q ≤ w)
    (hS : ∀ q : ℕ, q.Prime → q ∣ s.natAbs → q ∈ S)
    (hp : ∀ p ∈ P, p.Coprime s.natAbs) (hf : ∀ p ∈ P, ∀ q ∈ S, ¬q ∣ p) :
    |∑ p ∈ P, (sift S s (d*p) - model S s (d*p))| ≤ sieveError P S d s j w := by
  by_cases h : d.Coprime s.natAbs
  · have ha : ∑ p ∈ P, sift S s (d*p) = ((survivors P S d s).card : ℝ) * cramer S := by
      rw [← nsmul_eq_mul, ← sum_const, survivors, sum_filter]
      exact sum_congr rfl fun p hpp => sift_active hs h (hf p hpp)
    have hb : ∑ p ∈ P, model S s (d*p) = (P.card : ℝ) * model S s d := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun p hpp => model_ignore_prime d hs (hp p hpp) (hf p hpp)
    rw [sum_sub_distrib, ha, hb, model_eq hs h]
    have ht := mul_le_mul_of_nonneg_left (designated_sieve P S d s j hs hw hbound) (cramer_nonneg hs)
    unfold sieveError
    refine le_trans (le_of_eq ?_) ht
    nth_rw 3 [← abs_of_nonneg (cramer_nonneg hs)]
    rw [← abs_mul]
    congr 1
    ring
  · rw [sum_eq_zero (fun p _ => by rw [(both_zero hS h).1, (both_zero hS h).2, sub_zero]), abs_zero]
    exact sieveError_nonneg _ _ _ _ _ _ hs

end BeyondBox.MarkedComparison
