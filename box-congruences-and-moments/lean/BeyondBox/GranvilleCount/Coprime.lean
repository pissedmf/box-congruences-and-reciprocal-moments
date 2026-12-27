module

public import BeyondBox.GranvilleCount.Convergence
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# The primitive-vector density off the modulus
-/

@[expose] public section

noncomputable section

open Finset Filter ArithmeticFunction
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius Topology

/-- The coprimality sieve is over primes away from the chosen modulus. -/
def sieveTerm (q l : ℕ) : ℝ :=
  if l.Coprime q then (μ l : ℝ) / (l:ℝ)^2 else 0

def primitiveMass (q : ℕ) := ∑' l, sieveTerm q l

theorem sieveTerm_bound (q l : ℕ) : |sieveTerm q l| ≤ 1/(l:ℝ)^2 := by
  unfold sieveTerm
  split
  · rw [abs_div, abs_of_nonneg (sq_nonneg (l:ℝ))]
    exact div_le_div_of_nonneg_right (abs_mu _) (sq_nonneg _)
  · rw [abs_zero]
    positivity

theorem sieveTerm_summable (q : ℕ) : Summable (sieveTerm q) := by
  have h := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 2)
  simp only [Real.rpow_two] at h
  exact Summable.of_norm_bounded h (fun l ↦ by rw [Real.norm_eq_abs]; exact sieveTerm_bound _ _)

private theorem sieve_partial (q : ℕ) {N M : ℕ} (hN : 0 < N) (h : N ≤ M) :
    |(∑ l ∈ range (M+1), sieveTerm q l) - ∑ l ∈ range (N+1), sieveTerm q l| ≤
      1/(N:ℝ) - 1/(M:ℝ) := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih =>
    have hm : 0 < (M:ℝ) := by exact_mod_cast (hN.trans_le h)
    have hs : 1 / ((M+1:ℕ):ℝ)^2 ≤ 1/(M:ℝ) - 1/((M+1:ℕ):ℝ) := by
      push_cast
      field_simp
      linarith
    rw [sum_range_succ, add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add ih ((sieveTerm_bound _ _).trans hs)).trans_eq ?_)
    ring

theorem sieve_tail (q : ℕ) {N : ℕ} (hN : 0 < N) :
    |primitiveMass q - ∑ l ∈ Icc 1 N, sieveTerm q l| ≤ 1/(N:ℝ) := by
  have he : (∑ l ∈ Icc 1 N, sieveTerm q l) = ∑ l ∈ range (N+1), sieveTerm q l := by
    refine sum_subset (fun l hl ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hl).2))
      (fun l hl h ↦ ?_)
    have hl' := mem_range.mp hl
    have : l = 0 := by rw [mem_Icc] at h; omega
    simp [this, sieveTerm]
  rw [he]
  have ht := ((sieveTerm_summable q).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).sub_const (∑ l ∈ range (N+1), sieveTerm q l)
  refine le_of_tendsto ht.abs ?_
  filter_upwards [eventually_ge_atTop N] with M hM
  exact (sieve_partial q hN hM).trans (sub_le_self _ (by positivity))

theorem primitiveMass_pos (q : ℕ) : 0 < primitiveMass q := by
  have ht := (abs_le.mp (sieve_tail q (N := 2) (by decide))).1
  have h₁ : sieveTerm q 1 = 1 := by simp [sieveTerm]
  have h₂ := (abs_le.mp (sieveTerm_bound q 2)).1
  rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide, sum_insert (by decide),
    sum_singleton, h₁] at ht
  norm_num at ht h₂
  linarith

theorem sieve_remainder (q : ℕ) {P : ℝ} (hP : 1 ≤ P) :
    |primitiveMass q - ∑ l ∈ below P, sieveTerm q l| ≤ 2/P := by
  have hn := Nat.floor_pos.mpr hP
  have hn' : 1 ≤ (⌊P⌋₊:ℝ) := by exact_mod_cast hn
  refine (sieve_tail q hn).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [Nat.lt_floor_add_one P]

theorem harmonic_bound {P : ℝ} (hP : 1 ≤ P) :
    (∑ l ∈ below P, (l:ℝ)⁻¹) ≤ 1 + Real.log P := by
  simpa only [below, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_floor_le_one_add_log P hP

/-- A prime already imposed in the progression is omitted in the remaining sieve. -/
def primeBase (q p : ℕ) : ℝ :=
  if p ∣ q then 1 else 1 - 1/(p:ℝ)^2

theorem sieveTerm_mul (q : ℕ) {m n : ℕ} (hc : m.Coprime n) :
    sieveTerm q (m*n) = sieveTerm q m * sieveTerm q n := by
  simp only [sieveTerm, Nat.coprime_mul_iff_left,
    isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul, Nat.cast_mul, mul_pow]
  by_cases hm : m.Coprime q
  · by_cases hn : n.Coprime q
    · rw [ite_eq_left ⟨hm,hn⟩, ite_eq_left hm, ite_eq_left hn, mul_div_mul_comm]
    · rw [ite_eq_right (fun h ↦ hn h.2), ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h ↦ hm h.1), ite_eq_right hm, zero_mul]

theorem sieveTerm_local (q : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑' h : ℕ, sieveTerm q (p^h) = primeBase q p := by
  rw [tsum_eq_sum (s := {0,1}) (by
    intro h hh
    simp only [mem_insert, mem_singleton, not_or] at hh
    simp [sieveTerm, moebius_apply_prime_pow hp hh.1, hh.2]),
    sum_insert (by decide), sum_singleton]
  by_cases hd : p ∣ q <;>
    simp [primeBase, sieveTerm, moebius_apply_prime hp, hp.coprime_iff_not_dvd, hd, sub_eq_add_neg, neg_div]

theorem primitiveMass_product (q : ℕ) :
    HasProd (fun p : Nat.Primes ↦ primeBase q p) (primitiveMass q) := by
  have h := EulerProduct.eulerProduct_hasProd
    (show sieveTerm q 1 = 1 by simp [sieveTerm])
    (fun {_ _} hc ↦ sieveTerm_mul q hc) (sieveTerm_summable q).norm
    (show sieveTerm q 0 = 0 by simp [sieveTerm])
  exact h.congr_fun (fun p ↦ (sieveTerm_local q p.property).symm)

theorem all_primes_product :
    HasProd (fun p : Nat.Primes ↦ 1 - 1/((p:ℕ):ℝ)^2) (primitiveMass 1) := by
  refine (primitiveMass_product 1).congr_fun fun p ↦ ?_
  rw [primeBase, ite_eq_right (fun h ↦ p.property.ne_one (Nat.eq_one_of_dvd_one h))]

end BeyondBox.GranvilleCount
