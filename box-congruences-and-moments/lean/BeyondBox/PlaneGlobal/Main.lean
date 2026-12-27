module

public import BeyondBox.PlaneGlobal.Exclude
public import BeyondBox.PlaneGlobal.Assemble

/-!
# The frozen special fibre contradicts its strict dimension surplus
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

/-- The fixed local cutoffs exclude every frozen family with the strict
dimension surplus. All arithmetic choices and the reduction characteristic
may be made after the two uniform cutoffs are chosen. -/
theorem exclude {d : ℕ} (h : Geometry) (hr : CurveValuation.ResultantInput)
    (hd : 0 < d) : Exclude d := by
  intro γ hγ hrat hsum δ ζ hδ hζ _
  obtain ⟨E,L,hE⟩ := Laurent.local_bound hr hd hζ hsum hδ
  refine ⟨E,L,?_⟩
  intro k _ _ ℓ hℓ hchar hl T U
  obtain ⟨W⟩ := weights T hγ hrat
  obtain ⟨S⟩ := create h.flat W
  have hw : ∀ j, γ j ≤ 1 := by
    intro j
    fin_cases j
    · exact le_trans (le_add_of_nonneg_right (hγ 1).le) hsum.le
    exact le_trans (le_add_of_nonneg_left (hγ 0).le) hsum.le
  apply S.contradiction_of_ranks hw
  intro c
  obtain ⟨J,hJ⟩ := S.projected ℓ U h.components hd c
  have : CharP J.B.K ℓ := (Algebra.charP_iff k J.B.K ℓ).mp hchar
  exact (Nat.cast_le.mpr hJ).trans (hE J.data J.gradient J.contact
    (U.length c) (U.ratio c) hl hℓ.out (U.positive c) J.tests J.B.gauss J.profile J.dense)

end BeyondBox.PlaneGlobal
