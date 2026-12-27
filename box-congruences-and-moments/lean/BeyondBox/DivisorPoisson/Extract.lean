module

public import BeyondBox.DivisorPoisson.Divisors

/-!
# Extracting the squarefree part of a divisor band
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile

def selected (s : Finset ℕ) (n : ℕ) := n.primeFactors ∩ s

def picked (s : Finset ℕ) (r : ℕ) (X : ℝ) (n : ℕ) (t : ℝ) :=
  ∏ p ∈ selected s n, letter r (Real.log p / Real.log X) t

theorem selected_mass (s : Finset ℕ) {X : ℝ} (hX : 1 < X) {n : ℕ}
    (hn : n ≠ 0) (hnX : (n:ℝ) ≤ X) :
    (∑ p ∈ selected s n, |Real.log p / Real.log X|) ≤ 1 := by
  have hsub : selected s n ⊆ n.primeFactors := inter_subset_left
  have hp {p : ℕ} (h : p ∈ selected s n) := Nat.prime_of_mem_primeFactors (hsub h)
  have hp' {p : ℕ} (h : p ∈ selected s n) : (1:ℝ) ≤ p := by
    exact_mod_cast (hp h).one_lt.le
  have hdiv : (∏ p ∈ selected s n, p) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd _)
  have hx := Real.log_pos hX
  calc
    _ = (∑ p ∈ selected s n, Real.log p) / Real.log X := by
      rw [sum_div]
      refine sum_congr rfl fun p h => ?_
      exact abs_of_nonneg (div_nonneg (Real.log_nonneg (hp' h)) hx.le)
    _ ≤ 1 := by
      rw [div_le_iff₀ hx, one_mul, ← Real.log_prod (fun p h => by
        exact_mod_cast (hp h).ne_zero)]
      have hpp : 0 < ∏ p ∈ selected s n, (p : ℝ) := by
        apply prod_pos
        exact fun p h => lt_of_lt_of_le zero_lt_one (hp' h)
      refine Real.log_le_log hpp (le_trans ?_ hnX)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv

theorem shift_picked (s : Finset ℕ) (r : ℕ) {X : ℝ} (hX : 1 < X) {n : ℕ}
    (hn : n ≠ 0) (hnX : (n:ℝ) ≤ X) :
    Shift (r / 2) (picked s r X n) := by
  refine (Shift.prod (selected s n) (S := fun p => (r:ℝ) / 2 * |Real.log p / Real.log X|)
    (H := fun p => letter r (Real.log p / Real.log X)) (fun _ _ => shift_letter _ _)).mono ?_
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (selected_mass s hX hn hnX)

theorem divFT_contract (s : Finset ℕ) (r k : ℕ) (X : ℝ) {n : ℕ} (hn : n ≠ 0)
    (h : ∀ p ∈ s, ¬ p^2 ∣ n) :
    bandNorm k (divFT r X n) ≤ bandNorm k (picked s r X n) := by
  let F (p : ℕ) := divFT r X (p ^ n.factorization p)
  have hh (p : ℕ) (hp : p ∈ selected s n) : n.factorization p = 1 := by
    obtain ⟨hp',hs⟩ := mem_inter.mp hp
    obtain ⟨hpr,hpd,-⟩ := Nat.mem_primeFactors.mp hp'
    have hl := (hpr.pow_dvd_iff_le_factorization (k := 1) hn).mp (by simpa)
    have hu := mt (hpr.pow_dvd_iff_le_factorization (k := 2) hn).mpr (h p hs)
    omega
  have he : divFT r X n = fun t =>
      (∏ p ∈ n.primeFactors \ selected s n, F p t) * picked s r X n t := by
    funext t
    rw [divFT_factor r X hn, ← prod_sdiff (show selected s n ⊆ n.primeFactors
      from inter_subset_left)]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [hh p hp, pow_one, divFT_prime r X (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1)]
  have hex (p : ℕ) (hp : p ∈ n.primeFactors \ selected s n) : ∃ A, Shift A (F p) :=
    shift_divFT r X (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).ne_zero)
  choose! A hA using hex
  rw [he]
  apply (Shift.prod _ hA).contract
  unfold picked
  exact continuous_finsetProd _ (fun _ _ => (shift_letter _ _).cont)

end BeyondBox.DivisorPoisson
