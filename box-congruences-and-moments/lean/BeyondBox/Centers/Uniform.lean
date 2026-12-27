module

public import BeyondBox.Centers.Variance
public import BeyondBox.SelbergArc.Uniform

/-!
# Convergence uniformly over moving centers below both thresholds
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

theorem Direct.uniform (h : Direct S ξ μ c)
    (ht : 0 < t) (ht₁ : t < 1) (htc : t < 2/(μ-1)) : SelbergArc.Uniform S ξ t :=
  h.moments.first.uniform h.lower h.pos h.growth ht ht₁ htc

theorem uniform_centers (hi : Irrational α) (ht : 0 < t)
    (ht' : t < min 1 (criticalScale α)) :
    SelbergArc.Uniform differenceIndices (differencePhase α) t ∧
    ∀ A C : ℝ, 0 < A → 0 < C →
      SelbergArc.Uniform (productIndices A C) (productPhase α) t := by
  obtain ⟨ht₁,htc⟩ := lt_min_iff.mp ht'
  have he := finite_type_below ht htc
  have h := real_threshold ht htc
  exact ⟨(difference_direct hi he).uniform ht ht₁ h,
    fun _ _ ha hc => (product_direct hi he ha hc).uniform ht ht₁ h⟩

end Centers

end BeyondBox.Pairs
