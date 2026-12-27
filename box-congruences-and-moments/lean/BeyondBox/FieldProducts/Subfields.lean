module

public import BeyondBox.FieldProducts.Joint
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Finite Galois quotients and uniform subfield lists
-/

@[expose] public section

noncomputable section

open Function Finset IntermediateField InfiniteGalois
open scoped Classical

namespace BeyondBox.FieldProducts


variable {G : Type*} [Group G]

/-- Every surjection with open kernel produces a finite Galois field. -/
theorem field_of_quotient (ρ : Absolute →* G) (ho : IsOpen (ρ.ker : Set Absolute))
    (hs : Surjective ρ) :
    FiniteDimensional ℚ (fixedField ρ.ker) ∧ IsGalois ℚ (fixedField ρ.ker) ∧
      Nonempty (Gal((fixedField ρ.ker)/ℚ) ≃* G) := by
  let H : ClosedSubgroup Absolute := ⟨ρ.ker, ρ.ker.isClosed_of_isOpen ho⟩
  have : H.Normal := inferInstanceAs ρ.ker.Normal
  have he : (fixedField ρ.ker).fixingSubgroup = ρ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hf : FiniteDimensional ℚ (fixedField ρ.ker) :=
    (isOpen_iff_finite _).mp (by rw [he]; exact ho)
  exact ⟨hf, IsGalois.of_fixedField_normal_subgroup ρ.ker,
    ⟨(normalAutEquivQuotient H).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective ρ hs)⟩⟩

variable (G) [Finite G]

/-- For a given Galois field the possible subfields are indexed by
subgroups, without any Galois assumption on the subfield. -/
def subfields (E : Inside) : Finset Inside :=
  let := Fintype.ofFinite (Subgroup G)
  if h : IsGalois ℚ E ∧ Nonempty (Gal(E/ℚ) ≃* G) then
    let : IsGalois ℚ E := h.1
    let e := Classical.choice h.2
    let f := e.toMonoidHom.comp (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Closure) E)
    univ.image fun U : Subgroup G ↦ fixedField (U.comap f)
  else ∅

theorem subfields_card (E : Inside) : (subfields G E).card ≤ Nat.card (Subgroup G) := by
  let := Fintype.ofFinite (Subgroup G)
  unfold subfields
  split
  · exact card_image_le.trans (by rw [card_univ, Nat.card_eq_fintype_card])
  · simp

theorem mem_subfields {E F : Inside} (h : IsGalois ℚ E ∧ Nonempty (Gal(E/ℚ) ≃* G))
    (hle : F ≤ E) : F ∈ subfields G E := by
  let := Fintype.ofFinite (Subgroup G)
  let : IsGalois ℚ E := h.1
  let e := Classical.choice h.2
  let f := e.toMonoidHom.comp (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Closure) E)
  have hk : f.ker ≤ F.fixingSubgroup := by
    apply le_trans _ (fixingSubgroup_le hle)
    rw [← E.restrictNormalHom_ker]
    intro σ hσ
    exact e.injective ((MonoidHom.mem_ker.mp hσ).trans (map_one e).symm)
  rw [subfields, dite_eq_left h]
  exact mem_image.mpr ⟨F.fixingSubgroup.map f, mem_univ _, by
    change fixedField ((F.fixingSubgroup.map f).comap f) = F
    rw [Subgroup.comap_map_eq_self hk, InfiniteGalois.fixedField_fixingSubgroup]⟩

end BeyondBox.FieldProducts
