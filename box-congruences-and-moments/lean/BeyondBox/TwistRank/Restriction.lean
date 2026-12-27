module

public import BeyondBox.TwistRank.Branch
public import BeyondBox.TwistRank.General

/-!
# From the Tate-module factor to the improved counting exponent
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Asymptotics
open scoped Classical

namespace BeyondBox.TwistRank

/-- Scalar extension of the Galois action of a chosen three-cycle.
The two factors of X−1 remove the parity and complement directions
from the branch permutation module. -/
structure BranchData (K : Type*) [Field K] (r g : ℕ) where
  cycles : Finset ℕ
  length : ℕ → ℕ
  pos : ∀ i ∈ cycles, 0 < length i
  size : ∑ i ∈ cycles, length i = 2*g + 2
  jacobian : K[X]
  even_subsets : jacobian * (X-1)^2 = ∏ i ∈ cycles, (X ^ length i - 1)
  tate : (X^2+X+1)^r ∣ jacobian

variable {K T D : Type*} [Field K] [IsAlgClosed K] [CharP K 2] {r g : ℕ}

theorem BranchData.restriction (h : BranchData K r g) : 3*r ≤ 2*g + 2 := by
  have hd : (X^2+X+1 : K[X])^r ∣ ∏ i ∈ h.cycles, (X ^ h.length i - 1) := by
    rw [← h.even_subsets]
    exact dvd_mul_of_dvd_left h.tate _
  exact (branch_bound _ _ _ h.pos hd).trans_eq h.size

theorem branch_upper {c : ℝ} (S : T → Shape r) (hc : 0 < c)
    (R : ℝ → Finset D) (h : Conclusion R (beta S c))
    (hB : ∀ t, BranchData K r (S t).genus) :
    count R =O[atTop] fun X => X ^ min (2*c)
      (1 / (max (r+1) ((3*r+1)/2) : ℕ) : ℝ) :=
  irreducible_upper S hc R h fun t => (hB t).restriction

end BeyondBox.TwistRank
