module
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Squarefree

public import BeyondBox.SquareTail.Extra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Data of an imposed square and a large extra exceptional prime
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Icosahedron

def value (x : ℤ × ℤ × ℤ) : ℤ := R x.1 x.2.1 x.2.2
def index (x : ℤ × ℤ × ℤ) : ℤ := x.1 * J x.1 x.2.1
def boundary (x : ℤ × ℤ × ℤ) : ℤ := x.1 * value x

def singular (x : ℤ × ℤ × ℤ) (p : ℕ) : Prop :=
  ((p : ℤ) ∣ value x ∧ (p : ℤ) ∣ index x) ∨
  ((p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2.1)

structure Imposed (x : ℤ × ℤ × ℤ) (q : ℕ) : Prop where
  nonzero : boundary x ≠ 0
  squarefree : Squarefree q
  divides : (q : ℤ)^2 ∣ value x
  unit : ∀ p : ℕ, p.Prime → p ∣ q → ¬ (p : ℤ) ∣ index x

structure Factors (B : ℝ) (q : ℕ) : Prop where
  product : ∃ a b c : ℕ, q = a*b*c ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ B ≤ a ∧ B ≤ b ∧ B ≤ c

/-- Fixed congruences and compact local restrictions are part of the
domain on which the geometric comparison is available. -/
structure Conditions (H κ δ σ C : ℝ) (q : ℕ) (x : ℤ × ℤ × ℤ)
    : Prop extends Imposed x q where
  d_bound : (x.1.natAbs : ℝ) ≤ C * H
  u_bound : (x.2.1.natAbs : ℝ) ≤ C * H
  v_bound : (x.2.2.natAbs : ℝ) ≤ C * H^3
  size : ((boundary x).natAbs : ℝ) ≤ C * H^10
  lower : H^κ / C ≤ q
  upper : (q : ℝ) ≤ C * H^κ
  factors : Factors (H^σ) q
  exception : ∃ p : ℕ, p.Prime ∧ H^δ < p ∧ extra p q x

open Real

def places (z : ℤ) := z.natAbs.primeFactors

def mult (z : ℤ) (p : ℕ) := z.natAbs.factorization p

variable {z : ℤ} {p n : ℕ}

theorem prime_mem (hp : p ∈ places z) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem place_dvd (hp : p ∈ places z) : (p : ℤ) ∣ z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.dvd_of_mem_primeFactors hp

theorem mem_places (hz : z ≠ 0) (hp : p.Prime) (hd : (p : ℤ) ∣ z) :
    p ∈ places z := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hd
  exact Nat.mem_primeFactors.mpr ⟨hp, hd, Int.natAbs_ne_zero.mpr hz⟩

theorem mult_ge (hz : z ≠ 0) (hp : p.Prime) (hd : (p : ℤ)^n ∣ z) :
    n ≤ mult z p := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at hd
  exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hz)).mp hd

theorem one_le_mult (hp : p ∈ places z) : 1 ≤ mult z p := by
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  exact mult_ge (Int.natAbs_ne_zero.mp hn) (prime_mem hp) (by simpa using place_dvd hp)

theorem nonneg_log (hp : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_le)

theorem log_value (hz : z ≠ 0) :
    ∑ p ∈ places z, (mult z p : ℝ) * log p = log z.natAbs := by
  have he : ∏ p ∈ places z, p ^ mult z p = z.natAbs :=
    Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.mpr hz)
  have hn (p) (hp : p ∈ places z) : (p : ℝ) ^ mult z p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (prime_mem hp).ne_zero)
  conv_rhs => rw [← he, Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [log_prod hn]
  simp_rw [log_pow]

theorem log_support {A : Finset ℕ} (hA : A ⊆ places z) (hz : z ≠ 0) :
    ∑ p ∈ A, log p ≤ log z.natAbs := by
  rw [← log_value hz]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hA
    (fun p hp _ => nonneg_log (prime_mem hp))) ?_
  refine sum_le_sum fun p hp =>
    le_mul_of_one_le_left (nonneg_log (prime_mem hp)) ?_
  exact_mod_cast one_le_mult hp

theorem squarefree_log {q : ℕ} (hq : Squarefree q) :
    ∑ p ∈ q.primeFactors, log p = log q := by
  have hn (p) (hp : p ∈ q.primeFactors) : (p : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← log_prod hn, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]

theorem large_factors {A : Finset ℕ} {L : ℝ} (hz : z ≠ 0)
    (hA : A ⊆ places z) (hL : ∀ p ∈ A, L ≤ log p) :
    (A.card : ℝ) * L ≤ log z.natAbs := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum hL).trans (log_support hA hz)

theorem few_divisors {A : Finset ℕ} {T : ℝ} (hz : z ≠ 0)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ 1 ≤ log p) (hT : log z.natAbs ≤ T) :
    (((A.filter fun p : ℕ => (p : ℤ) ∣ z).card) : ℝ) ≤ T := by
  rw [← mul_one (((A.filter fun p : ℕ => (p : ℤ) ∣ z).card) : ℝ)]
  refine le_trans (large_factors hz ?_ ?_) hT
  · exact fun p hp => mem_places hz (hA p (mem_filter.mp hp).1).1 (mem_filter.mp hp).2
  · exact fun p hp => (hA p (mem_filter.mp hp).1).2

end BeyondBox.SquareTail
