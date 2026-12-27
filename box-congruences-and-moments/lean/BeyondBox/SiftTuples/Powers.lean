module

public import BeyondBox.SiftTuples.Brun
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prescribing the entire small-prime part by a single divisibility test
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)

/-- The product with the prescribed exponents. -/
def part (P : Finset ℕ) (e : ℕ → ℕ) : ℕ := ∏ p ∈ P, p ^ e p

include hp

theorem part_pos (e : ℕ → ℕ) : 0 < part P e :=
  prod_pos fun p h => pow_pos (hp p h).pos _

theorem part_val (e : ℕ → ℕ) (q : ℕ) :
    (part P e).factorization q = if q ∈ P then e q else 0 := by
  unfold part
  rw [Nat.factorization_prod_apply (fun p h => pow_ne_zero _ (hp p h).ne_zero)]
  by_cases hq : q ∈ P
  · rw [ite_eq_left hq, sum_eq_single_of_mem q hq, Nat.factorization_pow_self (hp q hq)]
    intro p h hpq
    rw [(hp p h).factorization_pow, Finsupp.single_eq_of_ne hpq.symm]
  · rw [ite_eq_right hq]
    refine sum_eq_zero fun p h => ?_
    have hne : q ≠ p := fun hqp => hq (hqp ▸ h)
    rw [(hp p h).factorization_pow, Finsupp.single_eq_of_ne hne]

theorem part_dvd_iff {n : ℕ} (hn : n ≠ 0) (e : ℕ → ℕ) :
    part P e ∣ n ↔ ∀ p ∈ P, e p ≤ n.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (part_pos hp e).ne' hn]
  constructor
  · intro h p hP
    simpa only [part_val hp, ite_eq_left hP] using h p
  · intro h p
    rw [part_val hp]
    split
    · exact h p ‹_›
    · exact Nat.zero_le _

/-- Exclude one further copy of each prime after taking out the prescribed part. -/
theorem valuations_iff {n : ℕ} (hn : n ≠ 0) (e : ℕ → ℕ) :
    (∀ p ∈ P, n.factorization p = e p) ↔
      part P e ∣ n ∧ ∀ p ∈ P, ¬part P e * p ∣ n := by
  have hd := (part_pos hp e).ne'
  constructor
  · intro h
    refine ⟨(part_dvd_iff hp hn e).mpr (fun p hP => (h p hP).ge), ?_⟩
    intro p hP hdp
    have hz := (Nat.factorization_le_iff_dvd
      (mul_ne_zero hd (hp p hP).ne_zero) hn).mpr hdp p
    rw [Nat.factorization_mul hd (hp p hP).ne_zero, add_apply, part_val hp,
      ite_eq_left hP, (hp p hP).factorization_self, h p hP] at hz
    exact Nat.not_succ_le_self _ hz
  · rintro ⟨⟨m, rfl⟩, hr⟩ p hP
    have hm : m ≠ 0 := (mul_ne_zero_iff.mp hn).2
    have hx : ¬p ∣ m := fun h => hr p hP (mul_dvd_mul_left _ h)
    rw [Nat.factorization_mul hd hm, add_apply, part_val hp, ite_eq_left hP,
      Nat.factorization_eq_zero_of_not_dvd hx, add_zero]

/-- Intersecting any family of additional-prime events gives a single progression. -/
theorem extra_iff {n d : ℕ} (hn : n ≠ 0) (hd : d ≠ 0) :
    (d ∣ n ∧ ∀ p ∈ P, d * p ∣ n) ↔ d * (∏ p ∈ P, p) ∣ n := by
  constructor
  · rintro ⟨⟨m, rfl⟩, h⟩
    have hm : m ≠ 0 := (mul_ne_zero_iff.mp hn).2
    apply mul_dvd_mul_left
    have hh : part P (fun _ => 1) ∣ m :=
      (part_dvd_iff hp hm _).mpr fun p hP =>
        ((hp p hP).dvd_iff_one_le_factorization hm).mp
          ((Nat.mul_dvd_mul_iff_left hd.bot_lt).mp (h p hP))
    simpa [part] using hh
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h,
      fun p hP => dvd_trans (mul_dvd_mul_left _ (dvd_prod_of_mem _ hP)) h⟩

end BeyondBox.SiftTuples
