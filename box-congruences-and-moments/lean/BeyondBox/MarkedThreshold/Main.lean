module

public import BeyondBox.MarkedThreshold.Uniform
public import BeyondBox.MarkedComparison.Main

/-!
# Asymptotic choice of the number of marked primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedThreshold

open BeyondBox.MarkedComparison Real

open Filter

/-- Arbitrary fixed savings in the outer logarithm L. One K = k+1 works
for all sufficiently large boxes, both primary and reserve ranges,
and all allowed partitions. The error uses the ambient product bound X. -/
theorem eventual_marked (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (s : ℤ) (hs : 0 < s.natAbs) (f r : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η < 1/16)
    (H : HughesInput s) (B : DistributionInput) :
    ∃ k : ℕ, ∀ᶠ L : ℝ in atTop, ∀ {J : Option α → Finset ℕ} {X : ℕ} (V : Ambient J s X),
      Comparable V L → ∀ (ρ : ℝ) (a : α → ℝ), 0 ≤ ρ →
        (∀ i, ρ + 8 * η ≤ a i) → (∀ i, a i ≤ 1/2) →
        ∀ γ : Type*, MarkedBound γ (layout X L ρ η a) V L k f r := by
  obtain ⟨k,hk⟩ := eventual_uniform α s hs f r hη hη' H B
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hk] with L hL h
  intro J X V hV ρ a hρ ha ha' γ
  exact h V hV _ rfl rfl (lower_band hL hρ hη ha) (upper_band hL hη ha') γ

end BeyondBox.MarkedThreshold
