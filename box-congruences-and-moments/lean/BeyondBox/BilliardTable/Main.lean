module

public import BeyondBox.BilliardTable.Construction
public import BeyondBox.BilliardTable.Ballot

/-!
# The multiplication table for the rectangular billiard law
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

/-- B10 from the strict ballot theorem as printed in the author-hosted version. -/
theorem tables_of_strict (mt : Mertens) (h : ∃ A, StrictBallot A) : Tables := by
  obtain ⟨A,b⟩ := h
  exact tables mt ⟨_,strict_to_ballot b⟩

theorem size_lower {i : ℕ} {T K R ξ δ : ℝ} (tab : Table i T K R ξ δ)
    (hδ : 0 ≤ δ) :
    √δ * (X i * density i) ≤ (tab.B.card : ℝ) := by
  have he : (goodPairs tab.B).card ≤ tab.B.card ^ 2 := by
    rw [sq, ← card_product]
    exact card_le_card (filter_subset _ _)
  have hh : (√δ * (X i * density i)) ^ 2 ≤ (tab.B.card : ℝ)^2 := by
    rw [mul_pow, sq_sqrt hδ]
    exact tab.lower.trans (by exact_mod_cast he)
  exact (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq (abs_of_nonneg (Nat.cast_nonneg _)))

end BeyondBox.BilliardTable
