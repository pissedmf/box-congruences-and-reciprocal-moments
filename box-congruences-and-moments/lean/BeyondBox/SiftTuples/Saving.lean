module

public import BeyondBox.SiftTuples.Omitted

/-!
# A uniform sieve ratio from two ordinary Mertens products
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

namespace SieveInterval

variable (I : SieveInterval)

def smallPrimes (c : ℕ) := I.extra.filter fun p => p ≤ c

def primeSaving (c : ℕ) := 2 * density I.extra / density (I.smallPrimes c)

theorem extra_prime : ∀ p ∈ I.extra, Nat.Prime p :=
  fun p h => I.prime p (mem_union_right _ h)

theorem primeSaving_pos (c : ℕ) : 0 < I.primeSaving c :=
  div_pos (mul_pos (by norm_num) (density_positive I.extra_prime))
    (density_positive fun p h => I.extra_prime p (mem_filter.mp h).1)

theorem active_density {d c r : ℕ} {s : ℤ} (hc : 0 < c) (hs : 2 * r ≤ c)
    (hd : 0 < d * s.natAbs) (hr : d * s.natAbs < 2 ^ r) :
    density (I.active d s) ≤ I.primeSaving c := by
  let D := I.extra \ I.active d s
  have hD : D ⊆ I.extra := sdiff_subset
  have hdiv : ∀ p ∈ D, p ∣ d * s.natAbs := by
    intro p hp
    obtain ⟨hp₀, hp₁⟩ := mem_sdiff.mp hp
    by_cases h : d.Coprime p
    · have hps : (p : ℤ) ∣ s := by
        by_contra hn
        exact hp₁ (mem_filter.mpr ⟨hp₀,h,hn⟩)
      obtain ⟨k, rfl⟩ := hps
      apply dvd_mul_of_dvd_right
      exact ⟨k.natAbs, by rw [Int.natAbs_mul, Int.natAbs_natCast]⟩
    · apply dvd_mul_of_dvd_left
      exact Classical.byContradiction fun hpd =>
        h ((I.extra_prime p hp₀).coprime_iff_not_dvd.mpr hpd).symm
  have hcnt := divisor_count (fun p h => I.extra_prime p (hD h)) hd hr hdiv
  have h₀ : density (I.smallPrimes c) / 2 ≤ density D :=
    omitted_bound I.extra_prime hD hc ((Nat.mul_le_mul_left 2 hcnt.le).trans hs)
  have h₁ : 0 < density (I.active d s) :=
    density_positive fun p h => I.extra_prime p (mem_filter.mp h).1
  have h₂ : density D * density (I.active d s) = density I.extra :=
    prod_sdiff (filter_subset _ _)
  have h₃ : 0 < density (I.smallPrimes c) :=
    density_positive fun p h => I.extra_prime p (mem_filter.mp h).1
  rw [primeSaving, le_div_iff₀ h₃]
  linarith [mul_le_mul_of_nonneg_right h₀ h₁.le]

theorem prime_count {d c r : ℕ} {s : ℤ} (hc : 0 < c) (hs : 2 * r ≤ c)
    (hd : 0 < d * s.natAbs) (hr : d * s.natAbs < 2 ^ r) :
    ((I.primeValues d s).card : ℝ) ≤ I.upper (I.primeSaving c) :=
  I.prime_bound (I.active_density hc hs hd hr)

theorem upper_nonneg {T : ℝ} (hT : 0 ≤ T) : 0 ≤ I.upper T := by
  have hH := I.H_nonneg
  have hB := I.band_nonneg
  unfold upper cost brunError
  positivity

end SieveInterval

end BeyondBox.SiftTuples
