module

public import BeyondBox.HyperTransfer.Conclusion
public import BeyondBox.HyperTranslate.RowScale
public import BeyondBox.HyperTranslate.SignedEffects

/-!
# The individual-centre comparison and the open signed input
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate

variable {b α s : ℝ}

/-- The proved bound under BH has an exponent excess between 2/31 and 1/11
over the sufficient row threshold. It makes no lower-bound claim for the rows. -/
theorem bh_gap (bh : HyperCompletion.BH) (hl : 7/11 ≤ b) (hu : b ≤ 20/31) :
    RowPower b (1-11/10*b) ((5*b-3)+rowGap b) ∧
    2/31 ≤ rowGap b ∧ rowGap b ≤ 1/11 := by
  rw [(optimal_gap hu).1,show 5*b-3+(2-3*b) = 2*b-1 by ring]
  exact ⟨row_comparison bh hl hu,by linarith,by linarith⟩

/-- The last cancellation input is an explicit hypothesis on separated dilates. -/
theorem signed_transfer (bh : HyperCompletion.BH) (hc : SignedCriterion)
    (hi : Irrational α) (he : reducedExponent α = (2:ℝ)) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (countDifferences α (11/10) s N : ℝ) / (s*(N:ℝ)^(9/10:ℝ)))
      atTop (𝓝 1) := by
  rw [show (9/10:ℝ) = 2-11/10 by norm_num]
  exact count_limit hs (optimized_row (row_of_signed bh hc) hi he hs)


end BeyondBox.HyperTransfer
