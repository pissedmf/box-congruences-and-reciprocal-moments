module

public import BeyondBox.FieldProducts.LocalTheory

/-!
# Everywhere unramified relative composita
-/

@[expose] public section

noncomputable section

open NumberField IntermediateField Function
open scoped Classical

namespace BeyondBox.FieldProducts


/-- Infinity and each finite prime above a rational prime. -/
def Everywhere {K L : Inside} (h : K ≤ L) : Prop :=
  arch ⊓ K.fixingSubgroup ≤ L.fixingSubgroup ∧
  ∀ p : ℕ, p.Prime → ∀ P : Ideal (𝓞 (extendScalars h)), P.IsPrime →
    (p : 𝓞 (extendScalars h)) ∈ P → P.inertia Gal((extendScalars h)/K) = ⊥

/-- The vanishing of relative inertia can be checked at one absolute
place over each prime, using normality over the rational field. -/
theorem everywhere_of_inertia (v : LocalTheory) {K L : Inside} (h : K ≤ L)
    [FiniteDimensional ℚ L] [IsGalois ℚ K] [IsGalois ℚ L]
    (harch : arch ⊓ K.fixingSubgroup ≤ L.fixingSubgroup)
    (hI : ∀ p : ℕ, p.Prime → v.I p ⊓ K.fixingSubgroup ≤ L.fixingSubgroup) :
    Everywhere h := by
  refine ⟨harch, fun p hp P hP hpP ↦ bot_unique ?_⟩
  intro σ hσ
  let e : Gal(L/ℚ) := σ.restrictScalars ℚ
  let P' : Ideal (𝓞 L) := P
  have he : e ∈ P'.inertia Gal(L/ℚ) := hσ
  obtain ⟨g, τ, hτ, hg⟩ := v.covers L p hp P' hP hpP e he
  have hK : g * τ * g⁻¹ ∈ K.fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff K _).mpr
    intro x hx
    let y : L := ⟨x, h hx⟩
    have hy : e y = y := σ.commutes (⟨x, hx⟩ : K)
    have hval : ((AlgEquiv.restrictNormalHom L (g * τ * g⁻¹)) y).val = x := by
      rw [hg]
      exact congrArg Subtype.val hy
    exact (AlgEquiv.restrictNormalHom_apply L _ y).symm.trans hval
  have hτK : τ ∈ K.fixingSubgroup := by
    have hu := (inferInstance : K.fixingSubgroup.Normal).conj_mem _ hK g⁻¹
    simpa [mul_assoc] using hu
  have hL := (inferInstance : L.fixingSubgroup.Normal).conj_mem _ (hI p hp ⟨hτ, hτK⟩) g
  rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker, hg] at hL
  exact Subgroup.mem_bot.mpr (AlgEquiv.ext fun x ↦ AlgEquiv.ext_iff.mp hL x)

variable {J : Type*}

/-- The relative Galois group and unramifiedness of the compositum. -/
def IndependentFields (K : Inside) (F : J → Inside) : Prop :=
  FiniteDimensional ℚ ↥(K ⊔ ⨆ i, F i) ∧
  IsGalois K (relative K F) ∧ Nonempty (Gal((relative K F)/K) ≃* (J → A5)) ∧
  Everywhere (le_sup_left : K ≤ K ⊔ ⨆ i, F i)

theorem independent_fields [Finite J] (v : LocalTheory) (K : Inside) (F : J → Inside)
    [FiniteDimensional ℚ K] [∀ i, FiniteDimensional ℚ (F i)] [IsGalois ℚ K]
    (ρ : J → Absolute →* A5)
    (hk : ∀ i, (ρ i).ker = (F i).fixingSubgroup)
    (hs : ∀ a : J → A5, ∃ σ ∈ K.fixingSubgroup, ∀ i, ρ i σ = a i)
    (ha : ∀ i, arch ⊓ K.fixingSubgroup ≤ (ρ i).ker)
    (hi : ∀ i, ∀ p : ℕ, p.Prime → v.I p ⊓ K.fixingSubgroup ≤ (ρ i).ker) :
    IndependentFields K F := by
  obtain ⟨hf, hg, he⟩ := relative_group K F ρ hk hs
  have : IsGalois ℚ ↥(K ⊔ ⨆ i, F i) := by
    apply (InfiniteGalois.normal_iff_isGalois _).mp
    rw [fixingSubgroup_sup, fixing_family]
    have : (⨅ i, (F i).fixingSubgroup).Normal :=
      Subgroup.normal_iInf_normal fun i ↦ by rw [← hk]; infer_instance
    infer_instance
  refine ⟨hf, hg, he, everywhere_of_inertia v le_sup_left ?_ ?_⟩
  · rw [fixingSubgroup_sup, fixing_family]
    exact le_inf inf_le_right (le_iInf fun i ↦ (ha i).trans_eq (hk i))
  · intro p hp
    rw [fixingSubgroup_sup, fixing_family]
    exact le_inf inf_le_right (le_iInf fun i ↦ (hi i p hp).trans_eq (hk i))

end BeyondBox.FieldProducts
