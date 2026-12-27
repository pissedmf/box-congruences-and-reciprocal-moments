module

public import BeyondBox.TwistAsymptotic.Seed
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Tactic.FieldSimp

/-!
# Reciprocal and cardinality estimates for the regular crossing tests
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossCensus

variable {L n : ℕ} {t : ℝ}

def primes (L : ℕ) (Y : ℝ) := (Icc (L+1) ⌊Y⌋₊).filter Nat.Prime

lemma mem_primes {p : ℕ} {Y : ℝ} (hy : 0 ≤ Y) :
    p ∈ primes L Y ↔ p.Prime ∧ L < p ∧ (p : ℝ) ≤ Y := by
  rw [primes, mem_filter, mem_Icc, Nat.le_floor_iff hy]
  exact and_comm

lemma primes_card {Y : ℝ} (hy : 0 ≤ Y) : ((primes L Y).card : ℝ) ≤ Y := by
  refine le_trans ?_ (Nat.floor_le hy)
  refine Nat.cast_le.mpr ((card_filter_le _ _).trans ?_)
  rw [Nat.card_Icc]
  omega

private lemma tail (hL : 100 ≤ L) (N : ℕ) :
    ∑ p ∈ Icc (L+1) N, 1 / (p : ℝ)^2 ≤ 1 / (L : ℝ) := by
  by_cases hn : N ≤ L
  · rw [Icc_eq_empty_of_lt (by omega : N < L+1),sum_empty]
    positivity
  suffices ∑ p ∈ Icc (L+1) N, 1 / (p : ℝ)^2 ≤ 1 / (L:ℝ) - 1 / (N:ℝ) from
    this.trans (sub_le_self _ (by positivity))
  have h : L ≤ N := by omega
  clear hn
  induction N, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Icc_succ_top (by omega : L + 1 ≤ m + 1)]
    refine (add_le_add_left ih _).trans ?_
    have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hi : 1 / ((m:ℝ)+1)^2 ≤ 1 / (m:ℝ) - 1 / ((m:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

lemma primes_tail (hL : 100 ≤ L) (Y : ℝ) :
    ∑ p ∈ primes L Y, 1 / (p : ℝ)^2 ≤ 1 / 100 := by
  have hl : 100 ≤ (L : ℝ) := by exact_mod_cast hL
  refine le_trans ?_ ((tail hL ⌊Y⌋₊).trans (by gcongr))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

private lemma room (ht : 10 ≤ t) : 4000 * t ≤ t ^ 5 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ht 4
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

lemma primes_reciprocal (L : ℕ) (ht : 10 ≤ t) :
    (∑ p ∈ primes L (t^270), (p : ℝ)⁻¹) ≤ t ^ 5 := by
  have ht' : 0 < t := by linarith
  have hb : 1 ≤ ⌊t ^ 270⌋₊ := Nat.le_floor (by simpa using (one_le_pow₀ (by linarith : 1 ≤ t) : 1 ≤ t ^ 270))
  have ha : primes L (t^270) ⊆ Icc 1 ⌊t^270⌋₊ := by
    intro p hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨he.pos,(mem_Icc.mp hp').2⟩
  calc
    _ ≤ ∑ p ∈ Icc 1 ⌊t^270⌋₊, (p : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg ha fun _ _ _ => by positivity
    _ ≤ 1 + Real.log ⌊t^270⌋₊ := by
      simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log ⌊t^270⌋₊
    _ ≤ 1 + Real.log (t^270) :=
      add_le_add_right (Real.log_le_log (by exact_mod_cast hb) (Nat.floor_le (by positivity))) _
    _ ≤ _ := by
      rw [Real.log_pow]
      norm_num
      refine le_trans ?_ (room ht)
      linarith only [ht, Real.log_le_sub_one_of_pos ht']

lemma factors_card (ht : 10 ≤ t) (hn : 0 < n) (hn' : (n : ℝ) ≤ t ^ 2000) :
    (n.primeFactors.card : ℝ) ≤ t ^ 5 := by
  have ht' : 0 < t := by linarith
  have hp : ∀ p ∈ n.primeFactors, 0 < (p:ℝ) := fun p h =>
    Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors h)
  have hc : (n.primeFactors.card : ℝ) * (1 / 2) ≤ Real.log (t ^ 2000) := by
    calc
      _ = ∑ _ ∈ n.primeFactors, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ p ∈ n.primeFactors, Real.log p := by
        refine sum_le_sum fun p h => ?_
        refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ)<2)
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le))
        have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
        rw [Real.log_inv] at hl
        norm_num at hl
        linarith
      _ ≤ Real.log n := by
        rw [← Real.log_prod (fun p h => (hp p h).ne')]
        refine Real.log_le_log (prod_pos hp) ?_
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
      _ ≤ _ := Real.log_le_log (by positivity) hn'
  rw [Real.log_pow] at hc
  linarith [Real.log_le_sub_one_of_pos ht', room ht]

end BeyondBox.CrossCensus
