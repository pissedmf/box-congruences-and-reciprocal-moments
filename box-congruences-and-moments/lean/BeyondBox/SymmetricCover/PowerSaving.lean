module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Specialization to six sheets
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.SymmetricCover

/-- A power-law main term, with the saving measured relative to it. -/
def Estimate (F : ℝ → ℝ) (a α δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, |F X - a * X ^ α| ≤ C * X ^ (α - δ)

def coefficient (V I : ℝ) := V * I / 4

theorem specialize (F E : ℝ → ℝ) (V I : ℝ)
    (hm : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      |F X - V / (2 * (↑(2 : ℕ) : ℝ)) * I * X ^ (2 / (14 : ℝ))| ≤
        C * X ^ ((2 - (1 - 2 * 6 / 14) / 2000) / (14 : ℝ)))
    (he : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      E X ≤ C * X ^ ((2 - (1 - 2 * 6 / 14) / 2000) / (14 : ℝ))) :
    Estimate F (coefficient V I) (1 / 7) (1 / 196000) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
        E X ≤ C * X ^ ((1 / 7 - 1 / 196000) : ℝ) := by
  have e : ((2 - (1 - 2 * 6 / 14) / 2000) / (14 : ℝ)) =
      1 / 7 - 1 / 196000 := by norm_num
  rw [e] at hm he
  rw [show (2 / (14 : ℝ)) = 1 / 7 by norm_num,
    show V / (2 * (↑(2 : ℕ) : ℝ)) * I = coefficient V I by
      unfold coefficient; push_cast; ring] at hm
  exact ⟨hm, he⟩

end BeyondBox.SymmetricCover
