module

public import BeyondBox.Statistics.Excess

/-!
# Two quantitative bounds for exceptional integers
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

theorem multiplicity_mean (X : ℕ) :
    ∑ n ∈ segmentN X, (cardFactors n:ℝ) ≤ X * (mass (smallPrimes X) + 1) := by
  rw [← Nat.cast_sum,factorial,cardFactors_eq_sum_factorization,Finsupp.sum,Nat.cast_sum]
  change ∑ p ∈ smallPrimes X, (X.factorial.factorization p:ℝ) ≤ _
  have ht (p) (hp : p ∈ smallPrimes X) : (X.factorial.factorization p:ℝ) ≤
      X * ((↑(p-1):ℝ)⁻¹) :=
    (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred (small_prime hp) X)).trans
      (Nat.cast_div_le.trans_eq (div_eq_mul_inv _ _))
  refine (sum_le_sum ht).trans ?_
  rw [← mul_sum]
  have hs := shift X
  rw [sum_sub_distrib] at hs
  unfold mass
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem excess (X : ℕ) :
    ∑ n ∈ segmentN X, ((cardFactors n:ℝ) - distinct (smallPrimes X) n) ≤ 2 * X := by
  have hl := first_lower (fun _ h => small_prime (X := X) h) X
  have hx := Nat.cast_le (α := ℝ) |>.mpr (small_card X)
  rw [sum_sub_distrib]
  linarith [multiplicity_mean X]

theorem markov {s t : Finset ℕ} {f : ℕ → ℝ} {a : ℝ} (h : s ⊆ t)
    (hl : ∀ x ∈ s, a ≤ f x) (hf : ∀ x ∈ t, 0 ≤ f x) :
    (s.card:ℝ) * a ≤ ∑ x ∈ t, f x := by
  have he := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul] at he
  exact he.trans (sum_le_sum_of_subset_of_nonneg h fun x hx _ => hf x hx)

def bad (X : ℕ) (q : ℝ) (S : Finset ℕ) :=
  (segmentN X).filter fun n => 0.0001*q ≤ |distinct S n - mass S|

def high (X : ℕ) (q : ℝ) :=
  (segmentN X).filter fun n => 0.1*q ≤ (cardFactors n:ℝ) - distinct (smallPrimes X) n

theorem bad_bound (hq : 0 < q) (hp : ∀ p ∈ S, Nat.Prime p)
    (hx : S.card ≤ X) (hm : mass S ≤ 20000*q) :
    ((bad X q S).card:ℝ)*q ≤ 6000000000000 * X := by
  have hh := markov (s := bad X q S) (t := segmentN X) (f := fun n => (distinct S n - mass S)^2)
    (a := (0.0001*q)^2) (filter_subset _ _) (fun n hn =>
      (pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2 2).trans_eq (sq_abs _))
    (fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ hq
  linarith [hh.trans (variance hp hx),mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg X)]

theorem high_bound (X : ℕ) (q : ℝ) : ((high X q).card:ℝ)*q ≤ 20 * X := by
  have hh := markov (s := high X q) (t := segmentN X)
    (f := fun n => (cardFactors n:ℝ) - distinct (smallPrimes X) n)
    (a := 0.1*q) (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    (fun _ _ => sub_nonneg.mpr (distinct_le _ _))
  linarith [hh.trans (excess X)]

end Size

end BeyondBox.Pairs
