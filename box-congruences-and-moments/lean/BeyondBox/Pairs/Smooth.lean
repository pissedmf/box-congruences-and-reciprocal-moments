module

public import BeyondBox.Pairs.Profiles

/-!
# Uniform smoothing of squarefree divisor sums
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier Divisor PrimeSum
open scoped ContDiff

namespace Buckets

variable {B : Buckets BoxIndex} {q D : ℝ}

def eligible (B : Buckets BoxIndex) (q : ℝ) (m : ℕ) :=
  B.supported m ∧ Squarefree m ∧ ∀ j, 1.999*q ≤ B.counts m j

/-- The squarefree divisor estimate of B03. Multiplying its normalized supremum
by 2 to the number of prime factors gives the unnormalized score here.
The upper cutoff on the count in each bin is unnecessary in this step. -/
theorem smooth {F : ℝ → ℂ} (b : ℝ) (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃q D : ℝ⦄ ⦃B : Buckets BoxIndex⦄, B.Quality q D →
      ∀ s : Finset ℕ, (∀ m ∈ s, B.eligible q m) →
      ∑ m ∈ s, score (translate F b) m / m ≤ K * exp (9920*q) := by
  obtain ⟨K,hK,hs⟩ := Experiment.smoothing b hc hd
  refine ⟨K,hK,?_⟩
  intro q D B h s he
  have hm := B.weighted (s := s) b hc hd.continuous
    (fun m hm => ⟨(he m hm).1,(he m hm).2.1⟩)
    (show 0 ≤ K * exp (-10080*q) by positivity)
    (fun m hm => hs q h.large _ (h.admissible _ (he m hm).2.2))
  refine hm.trans ?_
  rw [mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [h.total])) hK.le

end Buckets

end BeyondBox.Pairs
