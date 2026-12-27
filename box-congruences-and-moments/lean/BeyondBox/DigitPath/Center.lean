module

public import BeyondBox.DigitPath.Family
public import BeyondBox.ApproxPath.Transfer

/-!
# The quadratic statistic on the digit family
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory BeyondBox.ApproxPath BeyondBox.CommonFrequency
open scoped Classical

namespace BeyondBox.DigitPath


open BeyondBox.Pairs.Limit

/-- The closed, centre-zero count in the question. -/
def centredPairs (α s : ℝ) (N : ℕ) : ℕ :=
  (pairs (closeZero α (s*(N:ℝ)^(-(11/10:ℝ)))) N).card

/-- Explicit power saving at every fixed radius parameter. -/
def CentreLaw (α : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    |(centredPairs α s N:ℝ) - s*(N:ℝ)^(9/10:ℝ)| ≤
      C*(N:ℝ)^((9/10:ℝ)-1/500)

theorem centre_law {bad : Bad} (d : DigitTest bad) {α : ℝ} (h : α ∈ family32 bad) :
    CentreLaw α := by
  intro s hs
  have hp := (family32_approx d h hs).pair (by norm_num) (by norm_num) hs
    (by norm_num) (by norm_num)
  unfold PairSaving at hp
  rw [show (2:ℝ)-1.1 = 9/10 by norm_num,show (0.002:ℝ) = 1/500 by norm_num,
    show (1.1:ℝ) = 11/10 by norm_num] at hp
  exact hp

theorem family_result {bad : Bad} (d : DigitTest bad) :
    ENNReal.ofReal exponent32 ≤ dimH (family32 bad) ∧
    value (selected32 bad) ∈ family32 bad ∧
    ∀ α ∈ family32 bad, Bounded32 α ∧ CentreLaw α :=
  ⟨family32_dimension _,selected32_mem _,fun _ h => ⟨family32_bounded h,centre_law d h⟩⟩

end BeyondBox.DigitPath
