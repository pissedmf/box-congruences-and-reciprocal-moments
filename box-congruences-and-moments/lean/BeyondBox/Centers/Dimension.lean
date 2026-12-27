module

public import BeyondBox.Centers.Uniform
public import BeyondBox.MovingDimension.Dimension

/-!
# Exceptional dimensions for both moving centre lists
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

open MovingDimension MovingObstruction

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset ι} {ξ : ι → ℝ} {c : ℝ}

theorem Direct.dimension (h : Direct S ξ μ c)
    (ht : 0 < t) (htc : t < 2/(μ-1)) :
    dimH (failedCircle S ξ t) ≤ ENNReal.ofReal (max 0 (1 - (2*(2+t)/μ-2*t)/t)) :=
  upper_dimension_circle h.lower ht htc h.mono h.pos h.growth h.variance

theorem centers_dimension (hi : Irrational α) (ht : 0 < t)
    (htc : t < criticalScale α) (hA : 0 < A) (hC : 0 < C) :
    let d := ENNReal.ofReal (max 0 (1 - (2*(2+t)/(Limit.exponent α).toReal-2*t)/t))
    dimH (failedCircle differenceIndices (differencePhase α) t) ≤ d ∧
    dimH (failedCircle (productIndices A C) (productPhase α) t) ≤ d := by
  have he := finite_type_below ht htc
  have h := real_threshold ht htc
  exact ⟨(difference_direct hi he).dimension ht h,
    (product_direct hi he hA hC).dimension ht h⟩

theorem Direct.dimension_eleven (h : Direct S ξ 2 c) :
    dimH (failedCircle S ξ (11/10)) ≤ 2/11 :=
  (quotient_dim _).trans ((dimH_mono (failedSup_subset
    (by norm_num : (0:ℝ) < 11/10))).trans (eleven_tenths h.mono h.pos h.growth h.variance))

end Centers

end BeyondBox.Pairs
