module

public import BeyondBox.Sieve.Range

/-!
# Removing all medium primes and detecting repeated ones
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

variable {w m u v : ℕ} {W : Finset ℕ}

def part (q : ℝ) (w : ℕ) := radical (medium q ∩ w.primeFactors)

theorem support (q : ℝ) (w : ℕ) :
    (part q w).primeFactors = medium q ∩ w.primeFactors :=
  Nat.primeFactors_prod fun _ h => prime (mem_inter.mp h).1

theorem whole (q : ℝ) (w : ℕ) : part q w ∣ w :=
  (prod_dvd_prod_of_subset (medium q ∩ w.primeFactors) _ (fun p => p) inter_subset_right).trans w.prod_primeFactors_dvd

theorem simple (q : ℝ) (w : ℕ) : Squarefree (part q w) := by
  have h := Nat.squarefree_prod_primeFactors (part q w)
  rwa [support] at h

theorem count (q : ℝ) (w : ℕ) :
    cardFactors (part q w) = (medium q ∩ w.primeFactors).card := by
  rw [cardFactors_eq_sum_factorization,Finsupp.sum]
  change ∑ p ∈ (part q w).primeFactors, (part q w).factorization p = _
  have hh (p) (hp : p ∈ (part q w).primeFactors) : (part q w).factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree (simple _ _) (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  rw [sum_congr rfl hh,sum_const,smul_eq_mul,mul_one,support]

theorem outside (q : ℝ) (hw : w ≠ 0) :
    cardFactors w = (medium q ∩ w.primeFactors).card + cardFactors (w / part q w) := by
  have he := Nat.mul_div_cancel' (whole q w)
  have hd : w / part q w ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hw)
  have hc := cardFactors_mul (simple q w).ne_zero hd
  rwa [he,count] at hc

def clean (q : ℝ) (w : ℕ) := ∀ p ∈ medium q, ¬ p^2 ∣ w

theorem clean.avoids (h : clean q w) (hw : w ≠ 0) : ∀ p ∈ medium q, ¬p ∣ w / part q w := by
  intro p hp hd
  have he := (Nat.dvd_div_iff_mul_dvd (whole q w)).mp hd
  have hs : p ∈ (part q w).primeFactors := by
    rw [support]
    exact mem_inter.mpr ⟨hp,Nat.mem_primeFactors.mpr
      ⟨prime hp,dvd_of_mul_left_dvd he,hw⟩⟩
  apply h p hp
  rw [sq]
  exact (mul_dvd_mul (Nat.dvd_of_mem_primeFactors hs) (dvd_refl _)).trans he

theorem clean.coprime (h : clean q w) (hw : w ≠ 0) : (part q w).Coprime (w / part q w) := by
  refine Nat.coprime_of_dvd' fun p hp hd he => ?_
  have hs := Nat.mem_primeFactors.mpr ⟨hp,hd,(simple q w).ne_zero⟩
  rw [support] at hs
  exact (h.avoids hw _ (mem_inter.mp hs).1 he).elim

end Size

end BeyondBox.Pairs
