module

public import BeyondBox.MovingObstruction.Intervals
public import BeyondBox.MovingObstruction.Lists

/-!
# Converse for differences of squares and products
-/

@[expose] public section

noncomputable section

open Filter BeyondBox.MovingDimension
open scoped Classical

namespace BeyondBox.MovingObstruction

open scoped Topology

variable {α t A C : ℝ}

def differencePhase (α : ℝ) (p : ℕ × ℕ) : ℝ :=
  α * ((p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 2)

def productPhase (α : ℝ) (p : ℕ × ℕ) : ℝ := α * ((p.1 : ℝ) * p.2)

theorem differencePhase_eq (α : ℝ) :
    (fun i => α * (differenceFrequency i : ℝ)) = differencePhase α := by
  ext i
  simp [differenceFrequency, differencePhase]

theorem productPhase_eq (α : ℝ) :
    (fun i => α * (productFrequency i : ℝ)) = productPhase α := by
  ext i
  simp [productFrequency, productPhase]

/-- The count for `1 ≤ m < n ≤ N`, tested at the single scale `N^(-t)`. -/
theorem difference_failure (hα : Irrational α) (h : ConverseRange α t) (y : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ¬ Tendsto (fun N : ℕ =>
      intervalCount (differenceIndices N) (differencePhase α) (y N) ((N : ℝ) ^ (-t))
        (Set.Icc (-r) r) / ((differenceIndices N).card * (N : ℝ) ^ (-t)))
      atTop (𝓝 (2 * r)) := by
  rw [← differencePhase_eq]
  exact interval_failure hα h zero_lt_one (Eventually.of_forall fun _ => difference_bound) y

/-- The count for the rectangle `1 ≤ u ≤ AN, 1 ≤ v ≤ CN` with multiplicities. -/
theorem product_failure (hα : Irrational α) (h : ConverseRange α t)
    (hA : 0 < A) (hC : 0 < C) (y : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ¬ Tendsto (fun N : ℕ =>
      intervalCount (productIndices A C N) (productPhase α) (y N) ((N : ℝ) ^ (-t))
        (Set.Icc (-r) r) / ((productIndices A C N).card * (N : ℝ) ^ (-t)))
      atTop (𝓝 (2 * r)) := by
  rw [← productPhase_eq]
  exact interval_failure hα h (mul_pos hA hC)
    (Eventually.of_forall fun _ => product_bound hA.le hC.le) y

theorem difference_exceptional (hα : Irrational α) (h : ConverseRange α t) :
    exceptional differenceIndices (differencePhase α) t = Set.Ico 0 1 := by
  rw [← differencePhase_eq]
  exact all_exceptional hα h zero_lt_one (Eventually.of_forall fun _ => difference_bound)

theorem product_exceptional (hα : Irrational α) (h : ConverseRange α t)
    (hA : 0 < A) (hC : 0 < C) :
    exceptional (productIndices A C) (productPhase α) t = Set.Ico 0 1 := by
  rw [← productPhase_eq]
  exact all_exceptional hα h (mul_pos hA hC)
    (Eventually.of_forall fun _ => product_bound hA.le hC.le)

end BeyondBox.MovingObstruction
