module

public import BeyondBox.SquareSieve.Absolute
public import BeyondBox.SquareSieve.Consequences

/-!
# A Galois extension of a quadratic field with trivial relative inertia
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Function

/-- The relative group after taking the fixed field of a pair of characters.
The copy of K inside M is explicitly IntermediateField.restrict h. -/
theorem relative_iso {K M : QField} [IsGalois ℚ M] (h : K ≤ M)
    {ρ : GQ →* A5} (hker : M.fixingSubgroup = ρ.ker ⊓ K.fixingSubgroup)
    (hρ : Surjective (ρ.comp K.fixingSubgroup.subtype)) :
    Nonempty ((M ≃ₐ[IntermediateField.restrict h] M) ≃* A5) := by
  let F := IntermediateField.restrict h
  let θ := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ClosureQ) M
  have hθ : Surjective θ := AlgEquiv.restrictNormalHom_surjective ClosureQ
  have hfix : K.fixingSubgroup = F.fixingSubgroup.comap θ := by
    have h0 : (IntermediateField.lift F).fixingSubgroup = F.fixingSubgroup.comap θ :=
      F.map_fixingSubgroup ClosureQ
    simpa only [F,IntermediateField.lift_restrict] using h0
  let φ : K.fixingSubgroup →* F.fixingSubgroup :=
    (θ.comp K.fixingSubgroup.subtype).codRestrict F.fixingSubgroup fun g => by
      change g.val ∈ F.fixingSubgroup.comap θ
      rw [← hfix]
      exact g.prop
  have hφ : Surjective φ := by
    rintro ⟨σ,hσ⟩
    obtain ⟨g,rfl⟩ := hθ σ
    exact ⟨⟨g,by rw [hfix]; exact hσ⟩,rfl⟩
  have he : (ρ.comp K.fixingSubgroup.subtype).ker = φ.ker := by
    ext g
    change ρ g.val = 1 ↔ φ g = 1
    have hh : φ g = 1 ↔ θ g.val = 1 := ⟨fun hg => congrArg Subtype.val hg,fun hg => Subtype.ext hg⟩
    rw [hh]
    change g.val ∈ ρ.ker ↔ g.val ∈ θ.ker
    rw [show θ.ker = M.fixingSubgroup from M.restrictNormalHom_ker,hker]
    exact ⟨fun hg => ⟨hg,g.prop⟩,fun hg => hg.1⟩
  exact ⟨(IntermediateField.fixingSubgroupEquiv F).symm.trans
    ((QuotientGroup.liftEquiv _ hφ he).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective _ hρ))⟩

/-- Relative inertia vanishes at every conjugate of the chosen prolongation. -/
def Vanishes (I : Subgroup GQ) (K M : QField) : Prop :=
  ∀ g τ : GQ, τ ∈ I → g * τ * g⁻¹ ∈ K.fixingSubgroup →
    g * τ * g⁻¹ ∈ M.fixingSubgroup

theorem vanishes_of_inf {K M : QField} [IsGalois ℚ K] [IsGalois ℚ M]
    {I : Subgroup GQ} (h : I ⊓ K.fixingSubgroup ≤ M.fixingSubgroup) : Vanishes I K M := by
  intro g τ hτ hg
  have hk := (InfiniteGalois.normal_iff_isGalois K).mpr (by infer_instance)
  have hm := (InfiniteGalois.normal_iff_isGalois M).mpr (by infer_instance)
  apply hm.conj_mem
  apply h
  refine ⟨hτ,?_⟩
  simpa [mul_assoc] using
    hk.conj_mem _ hg g⁻¹

def GoodQuadratic (v : PrimePlaces) (a : ℕ) (K : QField) : Prop :=
  NumberField K ∧ IsGalois ℚ K ∧ Module.finrank ℚ K = 2 ∧
    (NumberField.IsTotallyReal K ↔ a = 1) ∧
    ∃ (M : QField) (h : K ≤ M), NumberField M ∧ IsGalois ℚ M ∧
      Nonempty ((M ≃ₐ[ℚ] M) ≃* A5 × C2) ∧
      IsGalois (IntermediateField.restrict h) M ∧
      Nonempty ((M ≃ₐ[IntermediateField.restrict h] M) ≃* A5) ∧
      Vanishes totallyRealPart.fixingSubgroup K M ∧
      ∀ p : ℕ, p.Prime → Vanishes (absoluteInertia (v.v p)) K M

theorem good_quadratic {v : PrimePlaces} {a : ℕ} {U : Subgroup GQ}
    (hu : QuadraticField v.data a U) : GoodQuadratic v a (fixedOf U) := by
  obtain ⟨hi,ho,hreal,χ,ρ,rfl,hop,onto,hs,hinf,hI⟩ := hu
  have kg : IsGalois ℚ (fixedOf χ.ker) := galois_open ho
  have hpair : IsOpen ((ρ.prod χ).ker : Set GQ) := by
    rw [MonoidHom.ker_prod]
    exact hop.inter ho
  let M := fixedOf (ρ.prod χ).ker
  have hm : M.fixingSubgroup = ρ.ker ⊓ χ.ker := by
    rw [show M = fixedOf (ρ.prod χ).ker from rfl,fix_open hpair,MonoidHom.ker_prod]
  have mg : IsGalois ℚ M := galois_open hpair
  have hKM : fixedOf χ.ker ≤ M := by
    rw [le_fields_iff,hm,fix_open ho]
    exact inf_le_right
  refine ⟨number_open ho,kg,(rank_open ho).trans hi,(real_open ho).trans hreal,
    M,hKM,number_open hpair,mg,iso_open hpair onto,by infer_instance,?_,?_,?_⟩
  · apply relative_iso hKM (ρ := ρ)
    · rw [fix_open ho]; exact hm
    · rw [fix_open ho]; exact hs
  · apply vanishes_of_inf
    rw [hm,fix_open ho]
    exact le_inf hinf inf_le_right
  · intro p hp
    apply vanishes_of_inf
    rw [hm,fix_open ho]
    exact le_inf (hI p hp) inf_le_right

theorem GoodQuadratic.sign {v : PrimePlaces} {K : QField} {a : ℕ}
    (h : GoodQuadratic v a K) (ha : a = 1 ∨ a = 3) :
    NumberField.IsTotallyComplex K ↔ a = 3 := by
  have : NumberField K := h.1
  have he := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [h.2.2.1] at he
  have hreal := h.2.2.2.1
  rw [← NumberField.nrComplexPlaces_eq_zero_iff] at hreal
  rw [← NumberField.nrRealPlaces_eq_zero_iff]
  omega

end BeyondBox.SquareSieve
