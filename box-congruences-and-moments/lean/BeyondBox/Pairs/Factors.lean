module

public import BeyondBox.Pairs.Supremum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.Divisors

/-!
# Each subset of a list of distinct primes contributes exactly one divisor
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier

namespace Divisor

variable {α : Type*} [Fintype α] [DecidableEq α] {p : α → ℕ}

def item (p : α → ℕ) (s : Finset α) := ∏ i ∈ s, p i

structure ListOf (p : α → ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  distinct : Function.Injective p

variable (h : ListOf p)

include h

omit [Fintype α] [DecidableEq α] in
theorem ListOf.factors (s : Finset α) : (item p s).primeFactors = s.image p := by
  have hp (q) (hq : q ∈ s.image p) : Nat.Prime q := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact h.prime i
  rw [← Nat.primeFactors_prod hp,prod_image h.distinct.injOn]
  rfl

omit [Fintype α] [DecidableEq α] in
theorem ListOf.squarefree (s : Finset α) : Squarefree (item p s) := by
  have he := Nat.squarefree_prod_primeFactors (item p s)
  rwa [h.factors s,prod_image h.distinct.injOn] at he

omit [Fintype α] [DecidableEq α] in
theorem ListOf.unique : Function.Injective (item p) := by
  intro s t he
  apply image_injective h.distinct
  rw [← h.factors,← h.factors,he]

omit [DecidableEq α] in
theorem ListOf.divisors :
    (item p univ).divisors = univ.image (item p) := by
  ext d
  rw [Nat.mem_divisors,mem_image]
  constructor
  · rintro ⟨hd,hn⟩
    let s := univ.filter fun i => p i ∈ d.primeFactors
    have he : s.image p = d.primeFactors := by
      have hh := Nat.primeFactors_mono hd hn
      rw [h.factors] at hh
      ext q
      constructor
      · intro hq
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        exact (mem_filter.mp hi).2
      intro hq
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hh hq)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hq⟩,rfl⟩
    refine ⟨s,mem_univ _,?_⟩
    have hf := Nat.prod_primeFactors_of_squarefree ((h.squarefree univ).squarefree_of_dvd hd)
    rwa [← he,prod_image h.distinct.injOn] at hf
  · rintro ⟨s,_,rfl⟩
    exact ⟨prod_dvd_prod_of_subset _ _ _ (subset_univ s),(h.squarefree _).ne_zero⟩

omit [DecidableEq α] in
theorem ListOf.sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ d ∈ (item p univ).divisors, f d = ∑ s : Finset α, f (item p s) := by
  rw [h.divisors,sum_image h.unique.injOn]

omit [Fintype α] [DecidableEq α] in
theorem ListOf.log_sum (s : Finset α) :
    Real.log (item p s) = ∑ i ∈ s, Real.log (p i) := by
  rw [item,Nat.cast_prod,log_prod]
  exact fun i _ => Nat.cast_ne_zero.mpr (h.prime i).ne_zero

theorem ListOf.signed (s : Finset α) :
    phase (fun i => log (p i)/2) s =
      log (item p s) - log (item p univ)/2 := by
  have he (i) : sign s i * (log (p i)/2) =
      (if i ∈ s then log (p i) else 0) - log (p i)/2 := by
    unfold sign; split <;> ring
  simp only [phase,he,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    ← sum_div,h.log_sum]

end Divisor

end BeyondBox.Pairs
