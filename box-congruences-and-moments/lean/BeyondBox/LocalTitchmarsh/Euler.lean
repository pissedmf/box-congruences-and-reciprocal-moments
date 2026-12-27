module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Absolute convergence and explicit tails of the generic local factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

/-- A summable majorant whose tails telescope. -/
def telescopeTerm (p : ℕ) : ℝ := (p : ℝ)⁻¹ * ((p : ℝ) - 1)⁻¹

theorem telescope_nonneg {p : ℕ} (hp : 1 < p) : 0 ≤ telescopeTerm p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) (inv_nonneg.mpr (by linarith))

theorem telescope_le (P : Finset ℕ) {N : ℕ} (hN : 0 < N) (hP : ∀ p ∈ P, N < p) :
    ∑ p ∈ P, telescopeTerm p ≤ (N : ℝ)⁻¹ := by
  induction P using Finset.strongInductionOn generalizing N with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl | h
    · simp
    let p := P.min' h
    have hp : p ∈ P := min'_mem _ h
    have hNp := hP p hp
    have hp' : 0 < p := hN.trans hNp
    have hrem : ∑ t ∈ P.erase p, telescopeTerm t ≤ (p : ℝ)⁻¹ := by
      refine ih (P.erase p) (erase_ssubset hp) hp' ?_
      intro t ht
      exact lt_of_le_of_ne (P.min'_le t (mem_erase.mp ht).2) (mem_erase.mp ht).1.symm
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hl : (N : ℝ) + 1 ≤ p := by exact_mod_cast hNp
    have ha : (0 : ℝ) < p := by linarith
    have hb : (0 : ℝ) < p - 1 := by linarith
    rw [← add_sum_erase _ _ hp]
    calc
      _ ≤ telescopeTerm p + (p : ℝ)⁻¹ := add_le_add le_rfl hrem
      _ = ((p : ℝ) - 1)⁻¹ := by unfold telescopeTerm; field_simp; ring
      _ ≤ (N : ℝ)⁻¹ := inv_anti₀ hn (by linarith)

/-- The local factor away from divisors of q and s. The exponent is k−1. -/
def freeFactor (r p : ℕ) : ℝ :=
  1 + (1 - (1 - (p : ℝ)⁻¹) ^ r) * ((p : ℝ) - 1)⁻¹

theorem freeFactor_eq (r : ℕ) {p : ℕ} (hp : 1 < p) :
    freeFactor r p = (1 - (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ r) / (1 - (p : ℝ)⁻¹) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp
  have hh : 0 < (p : ℝ) - 1 := by linarith
  have hp' : (0 : ℝ) < p := by linarith
  have hu : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  apply (eq_div_iff hu.ne').mpr
  unfold freeFactor
  generalize (1 - (p : ℝ)⁻¹) ^ r = t
  field_simp
  ring

theorem freeFactor_bounds (r : ℕ) {p : ℕ} (hp : 1 < p) :
    1 ≤ freeFactor r p ∧ freeFactor r p - 1 ≤ (r : ℝ) * telescopeTerm p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp
  have hu : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have ht : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hv : 0 ≤ ((p : ℝ) - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  unfold freeFactor telescopeTerm
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr (pow_le_one₀ hu.le (by linarith))) hv)
  rw [add_sub_cancel_left, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hv
  have he := one_add_mul_sub_le_pow (show -1 ≤ 1 - (p : ℝ)⁻¹ by linarith) r
  linarith

/-- The factors for the primes above N satisfying an arbitrary further restriction. -/
def aboveFactor (r N : ℕ) (keep : ℕ → Prop) (p : ℕ) : ℝ :=
  if p.Prime ∧ N < p ∧ keep p then freeFactor r p else 1

theorem aboveFactor_one_le (r N : ℕ) (keep : ℕ → Prop) (p : ℕ) :
    1 ≤ aboveFactor r N keep p := by
  unfold aboveFactor
  split
  · rename_i h
    exact (freeFactor_bounds r h.1.one_lt).1
  · exact le_rfl

theorem sum_log_tail (r : ℕ) {N : ℕ} (hN : 0 < N) (keep : ℕ → Prop) (P : Finset ℕ) :
    ∑ p ∈ P, Real.log (aboveFactor r N keep p) ≤ (r : ℝ) * (N : ℝ)⁻¹ := by
  let A := P.filter fun p => p.Prime ∧ N < p ∧ keep p
  have hA (p : ℕ) (hp : p ∈ A) : p.Prime ∧ N < p ∧ keep p := (mem_filter.mp hp).2
  simp only [aboveFactor, apply_ite Real.log, Real.log_one, ← sum_filter]
  calc
    _ ≤ ∑ p ∈ A, (r : ℝ) * telescopeTerm p := by
      apply sum_le_sum
      intro p hp
      have hf := freeFactor_bounds r (hA p hp).1.one_lt
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hf.1)).trans hf.2
    _ ≤ (r : ℝ) * (N : ℝ)⁻¹ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (telescope_le A hN fun p hp => (hA p hp).2.1)
        (Nat.cast_nonneg _)

/-- The full product and every cut tail converge, with a nonnegative log bounded by r/N.
For triples, N = 10^7 yields an upper bound of 2 × 10^(-7). -/
theorem product_tail (r : ℕ) {N : ℕ} (hN : 0 < N) (keep : ℕ → Prop) :
    Summable (fun p => Real.log (aboveFactor r N keep p)) ∧
    Multipliable (aboveFactor r N keep) ∧
    (1 ≤ ∏' p, aboveFactor r N keep p) ∧
    (∏' p, aboveFactor r N keep p) ≤ Real.exp ((r : ℝ) * (N : ℝ)⁻¹) := by
  have hn (p) := Real.log_nonneg (aboveFactor_one_le r N keep p)
  have hs := summable_of_sum_le hn (sum_log_tail r hN keep)
  have hp := Real.hasProd_of_hasSum_log
    (fun p => zero_lt_one.trans_le (aboveFactor_one_le r N keep p)) hs.hasSum
  refine ⟨hs, hp.multipliable, ?_, ?_⟩
  · rw [hp.tprod_eq]
    exact Real.one_le_exp_iff.mpr (tsum_nonneg hn)
  · rw [hp.tprod_eq]
    exact Real.exp_le_exp.mpr (hs.tsum_le_of_sum_le (sum_log_tail r hN keep))

end BeyondBox.LocalTitchmarsh
