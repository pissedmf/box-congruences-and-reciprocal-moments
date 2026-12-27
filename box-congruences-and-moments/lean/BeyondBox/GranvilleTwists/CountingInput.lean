module

public import BeyondBox.GranvilleCount.Arguments

/-!
# The analytic inputs to the distinct-twist argument
-/

@[expose] public section

noncomputable section

open BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.GranvilleTwists

variable {X : Type*} {n j : ℕ}

/-- The real-volume and progression estimates for a prescribed part,
together with the density majorant. -/
def CountingInput (L : Family X n j) (a : Part) (e V : ℝ) (ρ : ℕ → ℕ → ℝ) : Prop :=
  ∃ vol : ℝ → ℕ → ℝ, Progress j (L.congruences a e) vol ρ ∧
    VolumeEstimate j (exponent j n) V vol ∧ Density ρ

theorem CountingInput.arguments {L : Family X n j} {a : Part}
    {e V : ℝ} {ρ : ℕ → ℕ → ℝ} (h : CountingInput L a e V ρ) (he : 0 < e) :
    PowerSaving j (L.S a) (V/e * series (exponent j n) ρ) := by
  obtain ⟨vol,hc,hv,hρ⟩ := h
  exact L.asymptotic a he hc hv hρ

end BeyondBox.GranvilleTwists
