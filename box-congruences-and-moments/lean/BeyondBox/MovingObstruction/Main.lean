module

public import BeyondBox.MovingObstruction.Concrete
public import BeyondBox.MovingObstruction.Reduced

/-!
# The fixed-center converse and its exceptional set
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory BeyondBox.Pairs BeyondBox.MovingDimension
open scoped Classical

namespace BeyondBox.MovingObstruction

open scoped Topology

variable {α t A C : ℝ}

/-- Failure for at least one closed symmetric interval, tested at the
single scale in the converse. The radius is independent of N. -/
def FailsAt {ι : Type*} (S : ℕ → Finset ι) (ξ : ι → ℝ) (t y : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ¬ Tendsto (fun N : ℕ =>
    intervalCount (S N) ξ y ((N : ℝ) ^ (-t)) (Set.Icc (-r) r) /
      ((S N).card * (N : ℝ) ^ (-t))) atTop (𝓝 (2 * r))

theorem below_criticalScale_iff (hα : Irrational α) (ht : 0 < t) :
    t < criticalScale α ↔ Limit.exponent α < ((1 + 2 / t : ℝ) : EReal) := by
  simpa only [not_le] using not_congr (criticalScale_le_iff hα ht)

/-- For t at least two Dirichlet approximation suffices even at equality. -/
theorem converseRange_of_two_le (hα : Irrational α) (ht : 2 ≤ t) : ConverseRange α t := by
  have hp : 0 < t := by linarith
  have hd : 2 / t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  exact (converseRange_iff hα).mpr
    ⟨hp, recurrent_of_liouvilleWith ((liouvilleWith_two hα).mono (by linarith))⟩

/-- The infinite-exponent case imposes no upper or lower restriction beyond positivity. -/
theorem converseRange_of_infinite (h : Limit.exponent α = ⊤) (ht : 0 < t) :
    ConverseRange α t := by
  left
  simpa [criticalScale, h] using ht

/-- Fixed coefficient, either list, every center. -/
theorem centers_converse (hα : Irrational α)
    (ht : criticalScale α < t ∨ (t = criticalScale α ∧ 0 < t ∧ criticalLiminf α t < ⊤))
    (hA : 0 < A) (hC : 0 < C) (y : ℝ) :
    FailsAt differenceIndices (differencePhase α) t y ∧
    FailsAt (productIndices A C) (productPhase α) t y :=
  ⟨difference_failure hα ht (fun _ => y), product_failure hα ht hA hC (fun _ => y)⟩

/-- At and beyond the obstructed threshold the entire fundamental
domain is exceptional and therefore has Hausdorff dimension one. -/
theorem exceptional_dimension (hα : Irrational α) (ht : ConverseRange α t)
    (hA : 0 < A) (hC : 0 < C) :
    dimH (exceptional differenceIndices (differencePhase α) t) = 1 ∧
    dimH (exceptional (productIndices A C) (productPhase α) t) = 1 := by
  rw [difference_exceptional hα ht, product_exceptional hα ht hA hC]
  have h : Set.Ico (0 : ℝ) 1 ∈ 𝓝 (1 / 2) :=
    Ico_mem_nhds_iff.mpr ⟨by norm_num, by norm_num⟩
  simp [Real.dimH_of_mem_nhds h]

end BeyondBox.MovingObstruction
