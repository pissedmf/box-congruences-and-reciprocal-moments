module

public import BeyondBox.SphereBands.BandSet

/-!
# The supremum over all directions and all centres
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands


variable {d : ℕ}

def bandCounts (d : ℕ) (R H : ℝ) : Set ℝ :=
  {b | ∃ (v : Fin d → ℝ) (a : ℝ), (∑ i, v i ^ 2) = 1 ∧ b = (band R H a v).card}

/-- Supremum as written in the one-band estimate. -/
theorem OneBand.supremum (h : OneBand d) (hd : 3 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H : ℝ, 2 ≤ R → 0 ≤ H →
      sSup (bandCounts d R H) ≤ C * (1+H) * R ^ ((d : ℝ)-3+ε) := by
  obtain ⟨C, hc, hb⟩ := h.uniform ε hε
  refine ⟨C, hc, ?_⟩
  intro R H hR hH
  apply csSup_le
  · let j : Fin d := ⟨0, by omega⟩
    let v : Fin d → ℝ := fun i => if i = j then 1 else 0
    exact ⟨(band R H 0 v).card, v, 0, by simp [v, ite_pow], rfl⟩
  rintro _ ⟨v, a, hv, rfl⟩
  exact hb R H a v hR hH hv

end BeyondBox.SphereBands
