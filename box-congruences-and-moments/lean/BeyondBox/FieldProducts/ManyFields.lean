module

public import BeyondBox.FieldProducts.RootData
public import Mathlib.Data.Int.Interval

/-!
# Counting quadratic fields with independent unramified extensions
-/

@[expose] public section

noncomputable section

open NumberField Finset Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts


/-- A quadratic field of the chosen sign, with actual signed discriminant
`D`, and a family of totally real icosahedral fields whose compositum over
that base is everywhere unramified with full direct product group. -/
def HasMany (positive : Bool) (h : ℝ) (D : ℤ) : Prop :=
  ∃ N : ℕ, ∃ hn : 2 ≤ N, ∃ hs : Squarefree N,
    let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
      ⟨signed_not_square positive hn hs⟩
    let K := Quad (signed positive N)
    discr K = D ∧ (if positive then IsTotallyReal K else IsTotallyComplex K) ∧
    ∃ u : Finset ℕ, h ≤ (u.card : ℝ) ∧ ∃ F : u → Inside,
      (∀ i, Icosahedral (F i)) ∧ IndependentFields (inside K) F

/-- Count by the complete isomorphism invariant of a quadratic field. -/
def manyCount (positive : Bool) (h X : ℝ) : ℝ :=
  (((Icc (-(⌊X⌋₊ : ℤ)) (⌊X⌋₊ : ℤ)).filter (HasMany positive h)).card : ℝ)

namespace LocalTheory

variable (v : LocalTheory) (positive : Bool)

theorem has_many {h : ℝ} {N : ℕ} (hn : 2 ≤ N) (hs : Squarefree N)
    (hu : (v.data positive).Supports h N) :
    HasMany positive h ((signedFields positive).field N) := by
  let : Fact (¬ IsSquare ((signed positive N : ℤ) : ℚ)) :=
    ⟨signed_not_square positive hn hs⟩
  obtain ⟨u, hh, he, hj, hi⟩ := hu
  obtain ⟨hD, hsig⟩ := signed_field positive hn hs
  let K := inside (Quad (signed positive N))
  have hχ : ((v.data positive).χ N).ker = K.fixingSubgroup := character_ker positive hn hs
  have : IsGalois ℚ K := (InfiniteGalois.normal_iff_isGalois _).mp
    (by rw [← hχ]; infer_instance)
  have : FiniteDimensional ℚ K := inside_finite _
  let r (i : u) : RootData v i := Classical.choice (he i i.property).1.2.2
  let F (i : u) : Inside := (r i).E
  have : ∀ i, FiniteDimensional ℚ (F i) := fun i ↦ (r i).finite
  let ρ (i : u) := (v.data positive).ρ i
  have hk (i : u) : (ρ i).ker = (F i).fixingSubgroup := by
    change (v.representation i).ker = _
    rw [v.rep_eq (he i i.property).1]
    exact (r i).ker
  refine ⟨N, hn, hs, hD, hsig, u, hh, F, fun i ↦ (r i).icosahedral,
    independent_fields v K F ρ hk ?_ ?_ ?_⟩
  · intro a
    obtain ⟨σ, hσ, ha⟩ := hj a
    exact ⟨σ, hχ ▸ (MonoidHom.mem_ker.mpr hσ), ha⟩
  · intro i
    rw [← hχ]
    exact (hi i i.property).1
  · intro i p hp
    rw [← hχ]
    exact (hi i i.property).2 p hp

theorem count_lower {h X Y : ℝ}
    (hw : (signedFields positive).Witnesses (v.data positive) h X Y) :
    Y ≤ manyCount positive h X := by
  obtain ⟨s, hsize, h⟩ := hw
  apply hsize.trans
  exact Nat.cast_le.mpr (card_le_card (by
    intro D hD
    obtain ⟨_, hb, N, he, hn, hs, hu⟩ := h D hD
    have hd : D.natAbs ≤ ⌊X⌋₊ := Nat.le_floor hb
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), he ▸ v.has_many positive hn hs hu⟩))

theorem combined (supply : ∀ ε : ℝ, 0 < ε → ε < 55 / 94 → Supply v.Eligible (55 / 94 - ε))
    {c r : ℝ} (hc : 0 < c) (hcb : c < 55 / 94) (hr : r < 55 / 94 - c) :
    ∀ᶠ X : ℝ in atTop, X ^ r ≤ manyCount positive (c * log X / log (log X)) X :=
  ((signedFields positive).combined (v.data positive) supply hc hcb hr).mono
    fun _ hX ↦ v.count_lower positive hX

end LocalTheory

end BeyondBox.FieldProducts
