module

public import BeyondBox.PlaneGlobal.Original

/-!
# Quantifiers for the frozen-family exclusion
-/

@[expose] public section

noncomputable section

open BeyondBox.PlaneDeformation
open scoped Classical

namespace BeyondBox.PlaneGlobal

def Exclude (d : ℕ) : Prop :=
  ∀ (γ : Fin 2 → ℝ), (∀ i, 0 < γ i) → (∀ i, ∃ q : ℚ, γ i = q) →
    γ 0 + γ 1 < 1 → ∀ δ ζ : ℝ, 0 < δ → 0 < ζ → ζ < 1 →
    ∃ E L : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ)
      [Fact ℓ.Prime] [CharP k ℓ], E < ℓ →
      ∀ T : Frozen k (Fin 2) γ δ, Original T d E L ζ → False

end BeyondBox.PlaneGlobal
