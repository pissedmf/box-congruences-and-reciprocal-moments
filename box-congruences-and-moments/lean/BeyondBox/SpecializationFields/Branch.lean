module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The common ramification support and small branch ratios
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

/-- Product of the primes in a finite support. -/
def supportProduct (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

/-- Radical of a positive branch value. -/
def radical (n : ℕ) : ℕ := supportProduct n.primeFactors

/-- Repeated part of a branch value. The exponent at p is max(vₚ(n)-1,0). -/
def repeated (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)

theorem radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ h => Nat.pos_of_mem_primeFactors h

theorem radical_mul_repeated {n : ℕ} (hn : n ≠ 0) :
    radical n * repeated n = n := by
  unfold radical supportProduct repeated
  rw [← prod_mul_distrib]
  refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm
  apply prod_congr rfl
  intro p hp
  have hm := (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hn
  have hj := hm.mp (Nat.dvd_of_mem_primeFactors hp)
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hj]

theorem repeated_eq_div {n : ℕ} (hn : n ≠ 0) :
    repeated n = n / radical n := by
  apply Eq.symm
  exact Nat.div_eq_of_eq_mul_right (radical_pos n) (radical_mul_repeated hn).symm

/-- Good ramification is supported on the branch value and contains
every simple prime of that value outside the bad set. -/
structure BranchSupport (bad ram : Finset ℕ) (n : ℕ) : Prop where
  nonzero : n ≠ 0
  supported : ram ⊆ n.primeFactors
  simple : ∀ p ∈ n.primeFactors, p ∉ bad → n.factorization p = 1 → p ∈ ram

namespace BranchSupport

variable {bad ram : Finset ℕ} {n : ℕ} (h : BranchSupport bad ram n)

include h

theorem prod_dvd : supportProduct ram ∣ n := by
  exact (Finset.prod_dvd_prod_of_subset _ _ id h.supported).trans
    (show radical n ∣ n from ⟨repeated n, (radical_mul_repeated h.nonzero).symm⟩)

theorem prod_pos : 0 < supportProduct ram :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors (h.supported hp)

/-- A prime outside both supports has valuation at least two. -/
theorem radical_dvd :
    radical n ∣ supportProduct ram * supportProduct bad * repeated n := by
  let u (s : Finset ℕ) (p : ℕ) := if p ∈ s then p else 1
  have aux (s : Finset ℕ) : (∏ p ∈ n.primeFactors, u s p) ∣ supportProduct s := by
    unfold u supportProduct
    rw [← prod_filter]
    exact Finset.prod_dvd_prod_of_subset _ _ id fun _ hp => (mem_filter.mp hp).2
  apply dvd_trans _ (mul_dvd_mul (mul_dvd_mul (aux ram) (aux bad)) (dvd_refl (repeated n)))
  unfold radical supportProduct repeated
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  by_cases hram : p ∈ ram
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by simp [u, hram]) _) _
  by_cases hbad : p ∈ bad
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp [u, hbad]) _) _
  have hj := ((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization h.nonzero).mp
    (Nat.dvd_of_mem_primeFactors hp)
  have ne : n.factorization p ≠ 1 := fun he => hram (h.simple p hp hbad he)
  exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _

theorem ratio_dvd :
    n / supportProduct ram ∣ supportProduct bad * repeated n ^ 2 := by
  apply (Nat.mul_dvd_mul_iff_left h.prod_pos).mp
  rw [Nat.mul_div_cancel' h.prod_dvd, pow_two, ← mul_assoc, ← mul_assoc]
  exact (show n ∣ supportProduct ram * supportProduct bad * repeated n * repeated n by
    simpa only [radical_mul_repeated h.nonzero] using
      mul_dvd_mul h.radical_dvd (dvd_refl (repeated n)))

theorem ratio_pos : 0 < n / supportProduct ram :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h.nonzero) h.prod_dvd) h.prod_pos

end BranchSupport

/-- We can divide both values by just the common ramification support.
This avoids having to choose reduced fractions. -/
theorem small_ratio {bad ram : Finset ℕ} {n m : ℕ}
    (h₁ : BranchSupport bad ram n) (h₂ : BranchSupport bad ram m)
    (hbad : 0 < supportProduct bad) {L : ℝ}
    (kn : (repeated n : ℝ) ≤ L) (km : (repeated m : ℝ) ≤ L) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b * n = a * m ∧
      (a : ℝ) ≤ supportProduct bad * L ^ 2 ∧ (b : ℝ) ≤ supportProduct bad * L ^ 2 := by
  have bound (k : ℕ) (h : BranchSupport bad ram k) (hk : (repeated k : ℝ) ≤ L) :
      ((k / supportProduct ram : ℕ) : ℝ) ≤ supportProduct bad * L ^ 2 := by
    have hr : 0 < repeated k := Nat.pos_of_ne_zero fun he =>
      h.nonzero (by rw [← radical_mul_repeated h.nonzero, he, mul_zero])
    calc
      _ ≤ ((supportProduct bad * repeated k ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by positivity) h.ratio_dvd
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hk _) (by positivity)
  refine ⟨_, _, h₁.ratio_pos, h₂.ratio_pos, ?_, bound _ h₁ kn, bound _ h₂ km⟩
  calc
    _ = m / supportProduct ram * (n / supportProduct ram * supportProduct ram) := by
      rw [Nat.div_mul_cancel h₁.prod_dvd]
    _ = n / supportProduct ram * m := by
      rw [mul_left_comm, Nat.div_mul_cancel h₂.prod_dvd]

end BeyondBox.SpecializationFields
