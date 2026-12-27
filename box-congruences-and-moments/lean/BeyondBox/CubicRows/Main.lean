module

public import BeyondBox.CubicRows.Row

/-!
# The row hypothesis from standard facts on curves and the translated cubic monodromy
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicRows

open CubicFourier

/-- Uniform in the translated family, the row, and each subproduct. -/
theorem rows (h : Standard) {p : ℕ} [Fact p.Prime] (hp : 81 < p) (hm : p % 15 = 2) :
    RowModels p 1377 := by
  let Ω := AlgebraicClosure (ZMod p)
  let ι := algebraMap (ZMod p) Ω
  have ne (n : ℕ) (hn : 0 < n) (hn' : n ≤ 81) : (n : Ω) ≠ 0 := by
    have he : (n : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hn (hn'.trans_lt hp)
    rw [← map_natCast ι n]
    exact (map_ne_zero_iff ι ι.injective).mpr he
  have h2 : (2 : Ω) ≠ 0 := by simpa using ne 2 (by decide) (by decide)
  have h3 : (3 : Ω) ≠ 0 := by simpa using ne 3 (by decide) (by decide)
  have h5 : (5 : Ω) ≠ 0 := by simpa using ne 5 (by decide) (by decide)
  obtain ⟨s⟩ := has_slopes h2 h3 h5
  obtain ⟨A⟩ := h p Ω ι
  exact rows_aux ι A hp hm s h2 h3

end BeyondBox.CubicRows
