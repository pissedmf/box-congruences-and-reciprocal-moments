module

public import BeyondBox.Statistics.Variance

/-!
# Controlling excess multiplicity by the factorization of a factorial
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

def smallPrimes (X : ℕ) := X.factorial.primeFactors

theorem small_prime {p X : ℕ} (hp : p ∈ smallPrimes X) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem small_subset (X : ℕ) : smallPrimes X ⊆ segmentN X := by
  intro p hp
  exact mem_Icc.mpr ⟨(small_prime hp).pos,
    (small_prime hp).dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩

theorem small_card (X : ℕ) : (smallPrimes X).card ≤ X :=
  (card_le_card (small_subset X)).trans_eq (segment_card X)

theorem distinct_le (S : Finset ℕ) (n : ℕ) : distinct S n ≤ cardFactors n := by
  apply Nat.cast_le.mpr
  refine (card_le_card inter_subset_right).trans ?_
  rw [cardFactors_eq_sum_factorization,Finsupp.sum]
  have he : n.factorization.support = n.primeFactors := rfl
  rw [he]
  have h := sum_le_sum (s := n.primeFactors) (f := fun _ => 1)
    (g := fun p => n.factorization p) fun p hp =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (he.symm ▸ hp))
  simpa using h

theorem factorial (X : ℕ) :
    ∑ n ∈ segmentN X, cardFactors n = cardFactors X.factorial := by
  induction X with
  | zero => simp [segmentN]
  | succ X ih =>
    rw [segmentN,sum_Icc_succ_top (by omega),Nat.factorial_succ,
      cardFactors_mul (by omega) (Nat.factorial_ne_zero _),add_comm]
    exact congrArg _ ih

theorem shift (X : ℕ) :
    ∑ p ∈ smallPrimes X, (((p-1:ℕ):ℝ)⁻¹ - (p:ℝ)⁻¹) ≤ 1 := by
  let g (p : ℕ) := -((p:ℝ)⁻¹)
  have h : (smallPrimes X).image (fun p => p-1) ⊆ Icc 1 (X+1) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have hl := (small_prime hp).one_lt
    have hu := (mem_Icc.mp (small_subset X hp)).2
    exact mem_Icc.mpr (by omega)
  have hi : Set.InjOn (fun p : ℕ => p-1) ↑(smallPrimes X) := by
    intro p hp r hr he
    have := (small_prime hp).one_lt
    have := (small_prime hr).one_lt
    change p - 1 = r - 1 at he
    omega
  have hh (p) (hp : p ∈ Icc 1 (X+1)) (_ : p ∉ (smallPrimes X).image (fun r => r-1)) :
      0 ≤ g (p+1) - g p := by
    have hl : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p from (mem_Icc.mp hp).1)
    unfold g
    rw [sub_nonneg,neg_le_neg_iff]
    exact (inv_le_inv₀ (by positivity) hl).mpr (by exact_mod_cast Nat.le_succ p)
  have he := sum_le_sum_of_subset_of_nonneg (f := fun p => g (p+1) - g p) h hh
  rw [sum_image hi,sum_Icc_sub (by omega)] at he
  have heq (p) (hp : p ∈ smallPrimes X) :
      ((p-1:ℕ):ℝ)⁻¹ - (p:ℝ)⁻¹ = g (p-1+1) - g (p-1) := by
    rw [Nat.sub_add_cancel (small_prime hp).pos]
    unfold g
    ring
  rw [sum_congr rfl heq]
  refine he.trans ?_
  simp only [g,Nat.cast_one,inv_one]
  linarith [show 0 ≤ ((↑(X+1+1):ℝ)⁻¹) by positivity]

end Size

end BeyondBox.Pairs
