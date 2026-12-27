module

public import BeyondBox.LocalTitchmarsh.Euler
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# The dyadic mean of the reciprocal totient factor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

/-- The modulus-dependent finite Euler factor. -/
def qFactor (q : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, (1 + ((p : ℝ) - 1)⁻¹)

theorem qFactor_one_le (q : ℕ) : 1 ≤ qFactor q := by
  refine one_le_prod₀ fun p hp => le_add_of_nonneg_right (inv_nonneg.mpr ?_)
  exact sub_nonneg.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)

theorem qFactor_eq (q : ℕ) :
    qFactor q = ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  refine prod_congr rfl fun p hp => ?_
  have h : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have ht : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  ring

theorem qFactor_expand (q : ℕ) (P : Finset ℕ) (h : q.primeFactors ⊆ P) :
    qFactor q = ∑ S ∈ P.powerset, if S ⊆ q.primeFactors then
      ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ else 0 := by
  have he : P.powerset.filter (fun S => S ⊆ q.primeFactors) = q.primeFactors.powerset := by
    ext S
    simp only [mem_filter, mem_powerset]
    exact and_iff_right_of_imp fun hs => hs.trans h
  rw [qFactor, prod_one_add, ← sum_filter, he]

/-- A simultaneous subset of distinct prime factors requires divisibility by their product. -/
theorem multiplicity_bound (Q S : Finset ℕ) (N : ℕ)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ N) :
    (Q.filter fun q => S ⊆ q.primeFactors).card ≤ N / ∏ p ∈ S, p := by
  rw [← Nat.card_multiples']
  apply card_le_card
  intro q hq
  obtain ⟨hq, hs⟩ := mem_filter.mp hq
  obtain ⟨hpos, hle⟩ := hQ q hq
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hpos.ne',
    (prod_dvd_prod_of_subset S q.primeFactors id hs).trans (Nat.prod_primeFactors_dvd q)⟩

theorem average_subset (Q S : Finset ℕ) (N : ℕ) (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ N)
    (hS : ∀ p ∈ S, 1 < p) :
    (∑ q ∈ Q, if S ⊆ q.primeFactors then ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ else 0) ≤
      (N : ℝ) * ∏ p ∈ S, telescopeTerm p := by
  let d := ∏ p ∈ S, p
  have hd : 0 < d := prod_pos fun p hp => zero_lt_one.trans (hS p hp)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let T := Q.filter fun q => S ⊆ q.primeFactors
  have ht : T.card * d ≤ N := (Nat.le_div_iff_mul_le hd).mp (multiplicity_bound Q S N hQ)
  have ht' : (T.card : ℝ) ≤ N / (d : ℝ) := (le_div_iff₀ hd').mpr (by exact_mod_cast ht)
  have hn : 0 ≤ ∏ p ∈ S, ((p : ℝ) - 1)⁻¹ :=
    prod_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast (hS p hp).le))
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ht' hn).trans_eq ?_
  simp only [d, Nat.cast_prod, div_eq_mul_inv, telescopeTerm, prod_mul_distrib,
    prod_inv_distrib, mul_assoc]

/-- Average over any subset of the first N positive integers. Expanding q/φ(q) and
counting multiples costs at most exp(1) times N, uniformly in the subset. -/
theorem qFactor_mean (Q : Finset ℕ) (N : ℕ) (hQ : ∀ q ∈ Q, 0 < q ∧ q ≤ N) :
    ∑ q ∈ Q, qFactor q ≤ (N : ℝ) * Real.exp 1 := by
  let P := (range N.succ).filter Nat.Prime
  have hP (p : ℕ) (hp : p ∈ P) : 1 < p := (mem_filter.mp hp).2.one_lt
  have hsub (q : ℕ) (hq : q ∈ Q) : q.primeFactors ⊆ P := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_of_mem_primeFactors hp).trans (hQ q hq).2)), Nat.prime_of_mem_primeFactors hp⟩
  rw [sum_congr rfl (fun q hq => qFactor_expand q P (hsub q hq)), sum_comm]
  refine (sum_le_sum fun S hS => average_subset Q S N hQ
    (fun p hp => hP p ((mem_powerset.mp hS) hp))).trans ?_
  rw [← mul_sum, ← prod_one_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∏ p ∈ P, Real.exp (telescopeTerm p) := by
      exact prod_le_prod₀ (fun p hp => add_nonneg zero_le_one (telescope_nonneg (hP _ hp)))
        (fun p _ => by rw [add_comm]; exact Real.add_one_le_exp _)
    _ ≤ Real.exp 1 := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (by simpa using telescope_le P (N := 1) (by decide) hP)

end BeyondBox.LocalTitchmarsh
