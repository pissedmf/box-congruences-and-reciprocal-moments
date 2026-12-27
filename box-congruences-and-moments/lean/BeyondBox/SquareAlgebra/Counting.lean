module

public import BeyondBox.Icosahedron.Quintic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Counting a common squarefree part only once
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Real Filter

variable {s : ℕ} {κ C H : ℝ} {n : ℕ} {q : Fin s → ℕ}

/-- Any set of primes hitting the branch values divides the product with just
one copy of the common part. No coprimality assumptions are required. -/
theorem support_dvd (P : Finset ℕ) (hn : 0 < n) (hq : ∀ i, 0 < q i)
    (hP : ∀ p ∈ P, p.Prime ∧ ∃ i, p ∣ n * q i ^ 2) :
    (∏ p ∈ P, p) ∣ n * ∏ i, q i := by
  have hpos : 0 < n * ∏ i, q i := Nat.mul_pos hn (prod_pos fun i _ => hq i)
  have hs : P ⊆ (n * ∏ i, q i).primeFactors := by
    intro p hp
    obtain ⟨hpr, i, hi⟩ := hP p hp
    refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, hpos.ne'⟩
    rcases hpr.dvd_mul.mp hi with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right ((hpr.dvd_of_dvd_pow h).trans (dvd_prod_of_mem q (mem_univ i))) _
  exact (prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd _)

theorem support_logs (P : Finset ℕ) (hn : 0 < n) (hq : ∀ i, 0 < q i)
    (hP : ∀ p ∈ P, p.Prime ∧ ∃ i, p ∣ n * q i ^ 2) :
    (∑ p ∈ P, log (p : ℝ)) ≤ log n + ∑ i, log (q i : ℝ) := by
  have hpos : 0 < n * ∏ i, q i := Nat.mul_pos hn (prod_pos fun i _ => hq i)
  have hprod := Nat.le_of_dvd hpos (support_dvd P hn hq hP)
  have hprod' : (∏ p ∈ P, (p : ℝ)) ≤ (n : ℝ) * ∏ i, (q i : ℝ) := by
    have hh : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ ((n * ∏ i, q i : ℕ) : ℝ) := Nat.cast_le.mpr hprod
    simpa only [Nat.cast_prod, Nat.cast_mul] using hh
  have hp (p : ℕ) (h : p ∈ P) : (0 : ℝ) < p := by exact_mod_cast (hP p h).1.pos
  have hq' (i : Fin s) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hl := log_le_log (prod_pos hp) hprod'
  rw [log_prod (fun p h => (hp p h).ne'), log_mul (by positivity)
    (prod_ne_zero_iff.mpr fun i _ => (hq' i).ne'), log_prod (fun i _ => (hq' i).ne')] at hl
  exact hl

theorem support_bound (P : Finset ℕ) (hH : 0 < H) (hC : 0 < C)
    (hn : 0 < n) (hq : ∀ i, 0 < q i) (hn' : (n : ℝ) ≤ 7200 * H ^ 9)
    (hq' : ∀ i, (q i : ℝ) ≤ C * H ^ κ)
    (hP : ∀ p ∈ P, p.Prime ∧ ∃ i, p ∣ n * q i ^ 2) :
    (∑ p ∈ P, log (p : ℝ)) ≤ (9 + s * κ) * log H + log 7200 + s * log C := by
  have h₁ := log_le_log (show (0 : ℝ) < n by exact_mod_cast hn) hn'
  have h₂ (i : Fin s) := log_le_log (show (0 : ℝ) < q i by exact_mod_cast hq i) (hq' i)
  refine (support_logs P hn hq hP).trans ((add_le_add h₁ (sum_le_sum fun i _ => h₂ i)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, log_mul (by norm_num)
    (pow_ne_zero _ hH.ne'), log_pow, log_mul hC.ne' (Real.rpow_pos_of_pos hH κ).ne',
    log_rpow hH]
  push_cast
  exact le_of_eq (by ring)

/-- Make the truncation error fit into half of one unit of logarithmic height
by choosing a reciprocal integer. -/
theorem small_error (c : ℝ) : ∃ N : ℕ, 0 < N ∧ (N : ℝ)⁻¹ * c ≤ 1/2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (2*c))
  have hp := lt_of_le_of_lt (le_max_left 0 (2*c)) hN
  have hlt := lt_of_le_of_lt (le_max_right 0 (2*c)) hN
  refine ⟨N, by exact_mod_cast hp, ?_⟩
  rw [inv_mul_le_iff₀ hp]
  linarith

/-- The slope contradiction, allowing a fixed additive error. -/
theorem slope_contradiction {e : ℕ} (hs : 10 < (2 - κ) * s) (he : s ≤ e) (B : ℝ) :
    ∀ᶠ H : ℝ in Filter.atTop,
    (9 + (s : ℝ) * κ) * log H + log H / 2 + B < 2 * (e : ℝ) * log H := by
  filter_upwards [Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (max 0 (2*B)))]
    with H hH
  have hpos := lt_of_le_of_lt (le_max_left 0 (2*B)) hH
  have hB := lt_of_le_of_lt (le_max_right 0 (2*B)) hH
  have he' : (s : ℝ) ≤ e := by exact_mod_cast he
  have h := mul_lt_mul_of_pos_right hs hpos
  have h' := mul_le_mul_of_nonneg_right he' hpos.le
  linarith

theorem large_power (hκ : κ < 2) : ∃ s : ℕ, 0 < s ∧ 10 < (2 - κ) * s := by
  obtain ⟨s, hs⟩ := exists_nat_gt (10 / (2 - κ))
  have hpos : (0 : ℝ) < s := lt_trans (by have := sub_pos.mpr hκ; positivity) hs
  exact ⟨s, by exact_mod_cast hpos, (div_lt_iff₀' (sub_pos.mpr hκ)).mp hs⟩

end BeyondBox.SquareAlgebra
