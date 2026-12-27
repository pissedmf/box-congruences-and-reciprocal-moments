module

public import BeyondBox.Centers.Lists
public import BeyondBox.FrequencyWeights.Main

/-!
# Variance for translated intervals and nested increments
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

open MovingObstruction

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset ι} {ξ : ι → ℝ} {c : ℝ}

theorem Direct.listVariance (h : Direct S ξ μ c) : DyadicMax.ListVariance S ξ μ :=
  FrequencyWeights.listVariance_of_levelMoment h.moments.level h.mono h.growth h.lower

theorem moving_variances (hi : Irrational α) (he : Limit.exponent α ≠ ⊤)
    (hA : 0 < A) (hC : 0 < C) :
    let μ := (Limit.exponent α).toReal
    MovingDimension.Variance differenceIndices (differencePhase α) μ ∧
    MovingDimension.Variance (productIndices A C) (productPhase α) μ ∧
    DyadicMax.ListVariance differenceIndices (differencePhase α) μ ∧
    DyadicMax.ListVariance (productIndices A C) (productPhase α) μ := by
  have hd := difference_direct hi he
  have hp := product_direct hi he hA hC
  exact ⟨hd.variance,hp.variance,hd.listVariance,hp.listVariance⟩

end Centers

end BeyondBox.Pairs
