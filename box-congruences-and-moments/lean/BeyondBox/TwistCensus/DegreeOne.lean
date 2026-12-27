module

public import BeyondBox.TwistCensus.Branches

/-!
# Good-prime counts of the possible nonlinear factor
-/

@[expose] public section

noncomputable section

open Real Finset Filter BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames BeyondBox.TwistRootBounds
open scoped Classical

namespace BeyondBox.TwistCensus

namespace Branch

variable {A B : ℤ} {p : ℕ}

lemma remaining (hd : 4*A^3+27*B^2 ≠ 0)
    (a : Palette A B) (ha : a ∉ J A B) : insert a (J A B) = univ := by
  refine eq_of_subset_of_card_le (subset_univ _) ?_
  rw [card_univ,Fintype.card_fin,card_insert_of_notMem ha,J_card]
  rcases factor_cases hd with h | h <;> omega

/-- At a good prime the rational roots account for one simple affine
root each. If a nonlinear factor occurs, its share is the remainder. -/
theorem residual_count (hd : 4*A^3+27*B^2 ≠ 0) (hp : p.Prime)
    (hu : p ∉ (colors hd).bad) (a : Palette A B) (ha : a ∉ J A B) :
    (colors hd).r p a + (finiteBranches A B).card = (roots A B p).card := by
  have hj : ∑ i ∈ J A B, (colors hd).r p i = branchCount A B := by
    calc
      _ = ∑ _i ∈ J A B, 1 := sum_congr rfl (linear_count hd hp hu)
      _ = _ := by simp [J_card]
  have he := root_sum hd hp hu
  rw [← remaining hd a ha,sum_insert ha,hj,branchCount] at he
  omega

end Branch

end BeyondBox.TwistCensus
