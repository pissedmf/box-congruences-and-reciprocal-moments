module

public import BeyondBox.LocalAssembly.Block

/-!
# One suppression count and one lower threshold for all admissible outer boxes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.TupleBudgets Real Filter
open BeyondBox.MarkedThreshold

/-- The four external analytic estimates. The sieve scales, prime ranges,
    ordered records, coupling and all logarithmic savings are derived. -/
structure Inputs (s : ℤ) where
  marked : HughesInput s
  progression : DistributionInput
  products : ProductInput
  signs : HumphriesInput

variable {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ} {η ρ δ : ℝ} {s : ℤ}

theorem uniform (H : Inputs s) (hs : s ≠ 0) (D : ℝ)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hη' : η < 1/16) (hd : 0 ≤ δ)
    (hl : ∀ i, ρ + 8 * η ≤ α i) (hu : ∀ i, α i ≤ 1/2) :
    ∃ k : ℕ, ∀ᶠ L : ℝ in atTop, ∃ X : ℕ,
      ∀ {Q : ℕ} {I : ι → Segment} {M : ι → ℝ}, Sizes Q M α I D → log (scale Q M) = L →
        ∃ z : Setup Q X I M α s D L ρ η, Block z k δ := by
  have hs' := Int.natAbs_pos.mpr hs
  let n := Fintype.card ι
  obtain ⟨k, hk⟩ := eventual_marked ι s hs' (partitions δ) (rank n D)
    hη hη' H.marked H.progression
  obtain ⟨d, hd'⟩ := overlap_power n s
  have hR := precision_pos n
  refine ⟨k, ?_⟩
  filter_upwards [setup_eventually α D hs' hρ hη hη' hl, hk, hd',
    costs_eventually (Nat.succ_pos k) hρ hη hη' hl hu s D hd,
    estimable_eventually H.products H.signs α D ρ hs hR.le hη,
    rounding_eventually α D (LocalAssembly.precision n) hη,
    both_bound α D ρ hs H.products (Nat.succ_pos k) hη hη']
    with L hSetup hMarked hPower hCost hModel hRound hBoth
  obtain ⟨X, hX⟩ := hSetup
  refine ⟨X, ?_⟩
  intro Q I M h he
  let z := hX h he
  exact ⟨z, z.block (hCost z) hModel.1 (hModel.2 z) (hRound z) (hPower z.e)
    (hBoth z) (hMarked _ (z.e.comparable h he) ρ α hρ hl hu)⟩

end BeyondBox.LocalAssembly
