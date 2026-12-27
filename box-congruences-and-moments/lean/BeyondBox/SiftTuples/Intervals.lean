module

public import BeyondBox.SiftTuples.Affine

/-!
# Uniform cost of sieving the largest and remaining variables
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- A sieve interval and its two prime sets. The band primes are always used.
The extra primes are used only when testing a prime value. -/
structure SieveInterval where
  a : ℕ
  b : ℕ
  band : Finset ℕ
  extra : Finset ℕ
  j : ℕ
  ordered : a ≤ b
  prime : ∀ p ∈ band ∪ extra, Nat.Prime p

namespace SieveInterval

variable (I : SieveInterval)

def candidates : Finset ℕ := (Ico I.a I.b).filter fun n => ∀ p ∈ I.band, ¬p ∣ n

def H : ℝ := (I.b : ℝ) - I.a

def cost : ℝ :=
  brunError 2 I.H (I.band ∪ I.extra).card (∑ p ∈ I.band ∪ I.extra, 2 / (p:ℝ)) I.j

def upper (T : ℝ) : ℝ := I.H * (density I.band * T) + I.cost

theorem H_nonneg : 0 ≤ I.H := sub_nonneg.mpr (by exact_mod_cast I.ordered)

theorem band_nonneg : 0 ≤ density I.band := by
  refine prod_nonneg fun p h => ?_
  have h₁ : (1:ℝ) < p := by exact_mod_cast (I.prime p (mem_union_left _ h)).one_lt
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr h₁.le)

private theorem cost_mono {U : Finset ℕ} {d : ℕ} {s : ℤ}
    (h : U ⊆ I.extra) (hU : ∀ p ∈ U, d.Coprime p ∧ ¬ (p : ℤ) ∣ s) :
    brunError 2 I.H (I.band ∪ U).card
      (∑ p ∈ I.band ∪ U, (doubleClasses I.band U d s p).card / (p : ℝ)) I.j ≤ I.cost := by
  have hP : I.band ∪ U ⊆ I.band ∪ I.extra := union_subset_union (Subset.refl _) h
  have hc : ((I.band ∪ U).card : ℝ) ≤ (I.band ∪ I.extra).card := by
    exact_mod_cast card_le_card hP
  have hM : (∑ p ∈ I.band ∪ U, (doubleClasses I.band U d s p).card / (p:ℝ)) ≤
      ∑ p ∈ I.band ∪ I.extra, 2 / (p:ℝ) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity))
    refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (by positivity)
    rw [doubleClasses_card hU]
    split <;> split <;> norm_num
  unfold cost brunError
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) I.H_nonneg)
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · exact pow_le_pow_left₀ (by positivity) hM _

theorem uniform_bound {U A : Finset ℕ} {d : ℕ} {s : ℤ} {T : ℝ}
    (h : U ⊆ I.extra) (hU : ∀ p ∈ U, d.Coprime p ∧ ¬ (p : ℤ) ∣ s)
    (hT : density U ≤ T) (hA : A ⊆ I.candidates)
    (hv : ∀ v ∈ A, ∀ p ∈ U, ¬(p : ℤ) ∣ (d : ℤ) * v + s) :
    (A.card : ℝ) ≤ I.upper T := by
  have hP : I.band ∪ U ⊆ I.band ∪ I.extra := union_subset_union (Subset.refl _) h
  have h₀ := simultaneous I.ordered (B := I.band) (fun p hp => I.prime p (hP hp))
    hU A (fun _ ha => (mem_filter.mp (hA ha)).1)
    (fun _ ha => (mem_filter.mp (hA ha)).2) hv I.j
  exact h₀.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hT I.band_nonneg) I.H_nonneg) (I.cost_mono h hU))

theorem ordinary : (I.candidates.card : ℝ) ≤ I.upper 1 := by
  exact I.uniform_bound (d := 1) (s := 1) (empty_subset _) (by simp)
    (by simp [density]) (Subset.refl _) (by simp)

def active (d : ℕ) (s : ℤ) :=
  I.extra.filter fun p => d.Coprime p ∧ ¬ (p : ℤ) ∣ s

def primeValues (d : ℕ) (s : ℤ) :=
  I.candidates.filter fun v : ℕ => Nat.Prime ((d : ℤ) * v + s).natAbs ∧
    ∀ p ∈ I.extra, p < ((d : ℤ) * v + s).natAbs

theorem prime_bound {d : ℕ} {s : ℤ} {T : ℝ} (hT : density (I.active d s) ≤ T) :
    ((I.primeValues d s).card : ℝ) ≤ I.upper T := by
  refine I.uniform_bound (U := I.active d s) (A := I.primeValues d s) (d := d) (s := s) (filter_subset _ _)
    (fun p h => (mem_filter.mp h).2) hT (filter_subset _ _) ?_
  intro v hv p hp hdiv
  obtain ⟨hpr, hlt⟩ := (mem_filter.mp hv).2
  have hpe := (mem_filter.mp hp).1
  have hpp := I.prime p (mem_union_right _ hpe)
  have hh : p ∣ ((d:ℤ) * v + s).natAbs := by
    obtain ⟨k, hk⟩ := hdiv
    exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul, Int.natAbs_natCast]⟩
  exact (hlt p hpe).ne ((Nat.dvd_prime_two_le hpr hpp.two_le).mp hh)

end SieveInterval

end BeyondBox.SiftTuples
