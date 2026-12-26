module

public import BeyondBox.Pairs.Enumeration

/-!
# Summing all the factorial multipliers
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier Divisor

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Buckets

variable (D : Buckets ι) (n : ι → ℕ)

def totalMass := ∑ j, mass (D.primes j)

theorem multipliers (s : Finset (ι → ℕ)) :
    ∑ n ∈ s, D.multiplier n ≤ exp (2 * D.totalMass) := by
  let r (j) := (s.image (fun n => n j)).sup id + 1
  have hs : s ⊆ Fintype.piFinset (fun j => range (r j)) := by
    intro n hn
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_range.mpr (Nat.lt_succ_of_le
      (le_sup (f := id) (mem_image_of_mem (fun n => n j) hn)))
  have hu := sum_le_sum_of_subset_of_nonneg (f := D.multiplier) hs
    (fun _ _ _ => (D.multiplier_pos _).le)
  refine hu.trans ?_
  unfold multiplier totalMass
  rw [← prod_univ_sum _ (fun j (l : ℕ) => (2*mass (D.primes j))^l/l.factorial),
    mul_sum,exp_sum]
  exact prod_le_prod₀ (fun j _ => sum_nonneg fun _ _ => by have := D.pos j; positivity)
    fun j _ => Real.sum_le_exp_of_nonneg (by have := D.pos j; positivity) _

variable {s : Finset ℕ} {F : ℝ → ℂ} (b : ℝ)

theorem weighted (hc : HasCompactSupport F) (hd : Continuous F)
    (hs : ∀ m ∈ s, D.supported m ∧ Squarefree m)
    {E : ℝ} (he : 0 ≤ E)
    (hx : ∀ m ∈ s, (D.model (D.counts m)).law.avg
      ((D.model (D.counts m)).Z (translate F b)) ≤ E) :
    ∑ m ∈ s, score (translate F b) m / m ≤ exp (2*D.totalMass) * E := by
  let t := s.image D.counts
  have hh : ∀ m ∈ s, D.counts m ∈ t := fun _ hm => mem_image_of_mem _ hm
  rw [← sum_fiberwise_of_maps_to hh]
  refine le_trans (b := ∑ n ∈ t, D.multiplier n * E) (sum_le_sum ?_) ?_
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    refine (D.compare (D.counts m) b hc hd ?_).trans
      (mul_le_mul_of_nonneg_left (hx m hm) (D.multiplier_pos _).le)
    intro a ha
    obtain ⟨has,heq⟩ := mem_filter.mp ha
    rw [← heq]
    exact D.ordered (hs a has).1 (hs a has).2
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (D.multipliers _) he

end Buckets

end BeyondBox.Pairs
