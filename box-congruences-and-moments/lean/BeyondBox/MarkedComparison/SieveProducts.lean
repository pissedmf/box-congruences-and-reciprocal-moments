module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Int.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# The active primes and squarefree moduli
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

/-- The active primes for the designated prime p in the product dp. -/
def active (S : Finset ℕ) (d : ℕ) (s : ℤ) :=
  S.filter fun q => ¬q ∣ d * s.natAbs

def shift (s : ℤ) (n : ℕ) : ℤ := (n : ℤ) + s
def bad (d : ℕ) (s : ℤ) (q p : ℕ) : Prop := (q : ℤ) ∣ shift s (d * p)
def density (q : ℕ) : ℝ := ((q : ℝ) - 1)⁻¹
def modulus (T : Finset ℕ) := ∏ q ∈ T, q

theorem density_mem {q : ℕ} (hq : q.Prime) : density q ∈ Set.Icc (0:ℝ) 1 := by
  have ht : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

theorem modulus_pos {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) : 0 < modulus T :=
  prod_pos fun q hq => (hT q hq).pos

theorem modulus_factorization {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    (modulus T).primeFactors = T := Nat.primeFactors_prod hT

theorem modulus_dvd {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) (n : ℤ) :
    (modulus T : ℤ) ∣ n ↔ ∀ q ∈ T, (q : ℤ) ∣ n := by
  simp only [Int.natCast_dvd]
  constructor
  · exact fun h q hq => dvd_trans (dvd_prod_of_mem (fun q : ℕ => q) hq) h
  · intro h
    by_cases hn : n.natAbs = 0
    · rw [hn]; exact dvd_zero _
    · have hs : T ⊆ n.natAbs.primeFactors := fun q hq =>
        (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hT q hq, h q hq⟩
      exact (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hs).trans (Nat.prod_primeFactors_dvd _)

theorem modulus_totient {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    Nat.totient (modulus T) = ∏ q ∈ T, (q - 1) := by
  have hm := Nat.totient_mul_prod_primeFactors (modulus T)
  rw [modulus_factorization hT] at hm
  apply Nat.eq_of_mul_eq_mul_left (modulus_pos hT)
  rw [mul_comm _ (Nat.totient _)]
  exact hm

theorem modulus_density {T : Finset ℕ} (hT : ∀ q ∈ T, q.Prime) :
    ∏ q ∈ T, density q = (↑(Nat.totient (modulus T)) : ℝ)⁻¹ := by
  rw [modulus_totient hT, Nat.cast_prod, ← prod_inv_distrib]
  refine prod_congr rfl fun q hq => ?_
  rw [Nat.cast_sub (hT q hq).one_lt.le, Nat.cast_one]
  rfl

theorem modulus_range {S T : Finset ℕ} {d : ℕ} {s : ℤ} {w j : ℕ}
    (hs : ∀ q ∈ S, q.Prime) (hw : 1 ≤ w) (hbound : ∀ q ∈ S, q ≤ w)
    (ht : T ⊆ active S d s) (hj : T.card ≤ j) :
    modulus T ∈ (Icc 1 (w ^ j)).filter fun n => n.Coprime (d * s.natAbs) := by
  have hT (q : ℕ) (hq : q ∈ T) := hs q (mem_filter.mp (ht hq)).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨modulus_pos hT, ?_⟩, ?_⟩
  · calc
      _ ≤ ∏ _ ∈ T, w := prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun q hq => hbound _ (mem_filter.mp (ht hq)).1)
      _ = w ^ T.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right hw hj
  · exact Nat.coprime_prod_left_iff.mpr fun q hq =>
      (hT q hq).coprime_iff_not_dvd.mpr (mem_filter.mp (ht hq)).2

end BeyondBox.MarkedComparison
