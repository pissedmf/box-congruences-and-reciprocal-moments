module

public import BeyondBox.GranvilleCount.Convergence
public import BoxMoments.Pairing.Orient
public import Mathlib.NumberTheory.EulerProduct.Basic

/-!
# Normalized prime-power data and their uniform decay
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction
open scoped Classical

namespace BeyondBox.GranvilleCount

/-- Haar masses before imposing the exact-square-part condition. The local
estimate has one constant valid also at the finitely many exceptional primes. -/
structure LocalLaw (A : ℕ → ℕ → ℝ) : Prop where
  positive : ∀ p : ℕ, p.Prime → 0 < A p 0
  nonneg : ∀ p : ℕ, p.Prime → ∀ h, 0 ≤ A p h
  anti : ∀ p : ℕ, p.Prime → Antitone (A p)
  bound : ∃ D : ℝ, 1 ≤ D ∧ ∀ p : ℕ, p.Prime → ∀ h : ℕ, 0 < h →
    A p h / A p 0 * ((p:ℝ)^h)^2 ≤ D

/-- Normalized local factor for the divisibility test, with value 1 at 1. -/
def normalized (A : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else ∏ p ∈ m.primeFactors, A p (m.factorization p) / A p 0

/-- Product of local probabilities. The factor `B` accounts for all baseline
conditions, including primitive vectors at primes outside the modulus. -/
def law (A : ℕ → ℕ → ℝ) (B : ℝ) (m k : ℕ) := B * normalized A (m*k)

variable {A : ℕ → ℕ → ℝ} {B : ℝ}

@[simp] theorem normalized_zero : normalized A 0 = 0 := by simp [normalized]

@[simp] theorem normalized_one : normalized A 1 = 1 := by simp [normalized]

theorem LocalLaw.normalized_nonneg (hA : LocalLaw A) (m : ℕ) :
    0 ≤ normalized A m := by
  unfold normalized
  split
  · exact le_rfl
  exact prod_nonneg fun p hp ↦ div_nonneg (hA.nonneg _ (Nat.prime_of_mem_primeFactors hp) _)
    (hA.positive _ (Nat.prime_of_mem_primeFactors hp)).le

theorem normalized_mul {m n : ℕ} (h : Nat.Coprime m n) :
    normalized A (m*n) = normalized A m * normalized A n := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [normalized, ite_eq_right (mul_ne_zero hm hn), normalized, ite_eq_right hm,
    normalized, ite_eq_right hn, Nat.primeFactors_mul hm hn, prod_union h.disjoint_primeFactors,
    Nat.factorization_mul hm hn]
  congr 1
  · refine prod_congr rfl (fun p hp ↦ ?_)
    have hn' : p ∉ n.primeFactors := disjoint_left.mp h.disjoint_primeFactors hp
    have he : n.factorization p = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hn')
    rw [add_apply, he, add_zero]
  · refine prod_congr rfl (fun p hp ↦ ?_)
    have hm' : p ∉ m.primeFactors := disjoint_right.mp h.disjoint_primeFactors hp
    have he : m.factorization p = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hm')
    rw [add_apply, he, zero_add]

theorem LocalLaw.prime_power (hA : LocalLaw A) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    normalized A (p^k) = A p k / A p 0 := by
  by_cases hk : k = 0
  · simp [hk, (hA.positive p hp).ne']
  rw [normalized, ite_eq_right (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow hk hp,
    prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

theorem prime_factor_subpower {D ε : ℝ} (hD : 1 ≤ D) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → D^m.primeFactors.card ≤ C * (m:ℝ)^ε := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  have hr' : 0 < (r:ℝ) := by
    have : r ≠ 0 := fun h ↦ by rw [h, pow_zero] at hr; exact hr.not_ge hD
    positivity
  obtain ⟨C, hC, hs⟩ := BoxMoments.Pairing.divisor_subpower (div_pos he hr')
  have hc := zero_lt_one.trans_le hC
  refine ⟨C^r, by positivity, fun m hm ↦ ?_⟩
  have hd : 2^m.primeFactors.card ≤ m.divisors.card := by
    rw [Nat.card_divisors hm.ne', ← prod_const]
    exact Finset.prod_le_prod fun p hp ↦ Nat.succ_le_succ
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  have hd' : (2:ℝ)^m.primeFactors.card ≤ m.divisors.card := by exact_mod_cast hd
  refine (pow_le_pow_left₀ (zero_le_one.trans hD) hr.le m.primeFactors.card).trans ?_
  rw [← pow_mul, mul_comm r, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) (hd'.trans (hs m hm)) r).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hr'.ne']

theorem LocalLaw.density (hA : LocalLaw A) (hB : 0 < B) : Density (law A B) where
  zero := fun _ _ h ↦ by simp [law, h]
  nonneg := fun _ _ ↦ mul_nonneg hB.le (hA.normalized_nonneg _)
  decay := by
    intro ε he
    obtain ⟨D,hD,h⟩ := hA.bound
    obtain ⟨C,hC,hc⟩ := prime_factor_subpower hD he
    refine ⟨B*C, mul_pos hB hC, fun m k hm ↦ ?_⟩
    let t := m*k
    have ht : 0 < (t:ℝ) := by exact_mod_cast hm
    have hu : normalized A t * (t:ℝ)^2 ≤ C * (t:ℝ)^ε := by
      refine le_trans ?_ (hc t hm)
      rw [normalized, ite_eq_right hm.ne']
      conv => lhs; rhs; rw [Nat.prod_primeFactors_pow_factorization (show t ≠ 0 from hm.ne'), Nat.cast_prod]
      rw [← prod_pow, ← prod_mul_distrib, ← prod_const]
      refine Finset.prod_le_prod₀ (fun p hp ↦ mul_nonneg
        (div_nonneg (hA.nonneg _ (Nat.prime_of_mem_primeFactors hp) _)
          (hA.positive _ (Nat.prime_of_mem_primeFactors hp)).le) (sq_nonneg _)) ?_
      intro p hp
      rw [Nat.cast_pow]
      exact h p (Nat.prime_of_mem_primeFactors hp) _
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
    change B * normalized A t ≤ B * C * (t:ℝ)^(-2 + ε)
    rw [add_comm, Real.rpow_add ht, Real.rpow_neg ht.le, Real.rpow_two,
      ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc B, mul_assoc B]
    exact mul_le_mul_of_nonneg_left hu hB.le

end BeyondBox.GranvilleCount
