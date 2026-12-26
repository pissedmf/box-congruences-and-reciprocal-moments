module

public import BeyondBox.Sieve.Upper

/-!
# The number of sieve terms by unique factorization
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Sieve

variable {S W t : Finset ℕ} {w m k : ℕ} {A E : ℝ}

variable {Y : ℝ}

theorem length (ht : t ∈ subsets S k) (hp : ∀ p ∈ S, Nat.Prime p)
    (hy : 0 ≤ Y) (hs : ∀ p ∈ S, log p ≤ Y) :
    (radical t:ℝ) ≤ exp (k*Y) := by
  obtain ⟨ht,hk⟩ := mem_filter.mp ht
  have hh := mem_powerset.mp ht
  have hi : 0 < radical t := prod_pos fun p h => (hp p (hh h)).pos
  rw [← log_le_iff_le_exp (by exact_mod_cast hi),radical,Nat.cast_prod,
    log_prod (fun p h => by exact_mod_cast (hp p (hh h)).ne_zero)]
  refine (sum_le_card_nsmul _ _ _ fun p h => hs p (hh h)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hy

theorem size (k : ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hy : 0 ≤ Y) (hs : ∀ p ∈ S, log p ≤ Y) :
    ((subsets S k).card:ℝ) ≤ exp (k * Y) := by
  have he (t) (ht : t ∈ subsets S k) : (radical t).primeFactors = t :=
    Nat.primeFactors_prod fun p h => hp p (mem_powerset.mp (mem_filter.mp ht).1 h)
  have hi : Set.InjOn radical ↑(subsets S k) := by
    intro t ht u hu h
    rw [← he _ ht,h,he _ hu]
  have hu : (subsets S k).image radical ⊆ Icc 1 ⌊exp (k * Y)⌋₊ := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    have hp' (p) (h : p ∈ t) := hp p (mem_powerset.mp (mem_filter.mp ht).1 h)
    exact mem_Icc.mpr ⟨prod_pos (fun p h => (hp' p h).pos),Nat.le_floor (length ht hp hy hs)⟩
  have ha := card_le_card hu
  rw [card_image_of_injOn hi,Nat.card_Icc,Nat.add_sub_cancel] at ha
  exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))

theorem upper_sieve (h : Distribution W A E) (ha : 0 ≤ A) (he : 0 ≤ E)
    (hm : 0 < m) (hp : ∀ p ∈ S, Nat.Prime p)
    (hk : Even k) (hsize : 3 * mass S ≤ k * log 2) (hy : 0 ≤ Y) (hs : ∀ p ∈ S, log p ≤ Y) :
    ((avoid W S m).card:ℝ) ≤ A/m * (2 * exp (-mass S)) + exp (k*Y) * E :=
  (raw h ha hm hp hk hsize).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (size _ hp hy hs) he))

end Sieve

end BeyondBox.Pairs
