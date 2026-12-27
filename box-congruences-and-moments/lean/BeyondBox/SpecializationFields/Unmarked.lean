module

public import BeyondBox.SpecializationFields.Canonical
public import BeyondBox.SpecializationFields.FibreLabels
public import BeyondBox.SpecializationFields.Schemes
public import BeyondBox.SpecializationFields.Subsets

/-!
# The field-count theorem for unmarked isomorphism classes of finite fibre algebras
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory BoxMoments.Geometry BeyondBox.BranchFactors BeyondBox.FieldParameters
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace FibreAlgebra

open EmbeddedField FixedCover BeyondBox.FieldParameters.Canonical

variable {τ ι X : Type*} [Fintype ι] {m b B : ℕ} {A : Reduced τ}
    {pairs : Datum → Prop} {Z : Cover A ι m B} {hv : Truncated pairs} {M : Models pairs A}

/-- Direct definition of the output field set, independent of model choices. -/
def Numbered.classes (U : Numbered τ m) (X : ℝ) : Finset Unmarked :=
  ((finite_at X).toFinset.image classOf).filter fun k =>
    ∃ x, connected (U.labels x) ∧ asField (U.labels x) = k

theorem Numbered.mem_classes (U : Numbered τ m) (X : ℝ) (E : EmbeddedField) :
    E.classOf ∈ U.classes X ↔
      (E.absDisc : ℝ) ≤ X ∧ ∃ x, Nonempty ((U.fibre x).carrier ≃ₐ[ℚ] E.1) := by
  rw [classes,mem_filter]
  apply and_congr
  · constructor
    · intro h
      obtain ⟨F,hF,he⟩ := mem_image.mp h
      have hd := congrArg classDisc he
      rw [classDisc_classOf,classDisc_classOf] at hd
      rw [← hd]
      exact (finite_at X).mem_toFinset.mp hF
    intro h
    exact mem_image.mpr ⟨E,(finite_at X).mem_toFinset.mpr h,rfl⟩
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,label_eq.mp (faithful hx (show connected (ofField E).label from ⟨E,rfl⟩)
      (he.trans (asField_ofField E).symm))⟩
  rintro ⟨x,h⟩
  have he : U.labels x = (ofField E).label := label_eq.mpr h
  refine ⟨x,?_⟩
  rw [he,asField_ofField]
  exact ⟨⟨E,rfl⟩,rfl⟩

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
    {valid : ∀ α : Type, FamilyAction (L ≃ₐ[k] L) τ α → Prop}
    {K : Type} [Field K] [CharZero K] {F : SplitForm K A.r} {A₀ : PrimitiveChart F A.h A.F}
    {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ τ] {U : Numbered τ m}
    {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)]
    {μ : ∀ p, Measure (Y p)} [∀ p, IsFiniteMeasure (μ p)]
    {hb : 0 < b} {hz : Z.bad ∣ b} {G : Region (2 * (m : ℝ) / B)}

/-- The conditional specialization formula with actual finite reduced fibre
algebras. The same fixed-cover bound is used for both types of auxiliary cover.
No asymptotic assumption on the parameter or field count appears here. -/
theorem unmarked_fields
    (D : GraphData A₀ A₀ U U (sameOrbit Γ) valid)
    (serre : Serre A.h valid)
    (subsets : ∀ j ∈ Ico 1 m, valid (Selection m j) (subsetAction D.original U j))
    (H : HeathBrown F F) (symm : Symmetry Γ U.labels)
    (d : Label → ℕ) (hd : ∀ t, discriminant d (U.labels t) = Z.disc t)
    (W : Family X μ m B b) (hg : W.loss hb ≤ G.C) (I : Inputs Z hv M hb hz G W.depths) :
    let c := G.V / (2 * (Fintype.card Γ : ℝ)) *
      ∏' p, ∫ y, localWeight B p ((W.place p).v y) ((W.place p).d y) ∂μ p
    0 < c ∧ Expansion (fun X => (U.classes X).card) c
      (2 / B) ((2 - saving m B) / B) := by
  let N := counted Z hv M connected (f := U.labels) (d := discriminant d) hd
  let Q := realization (F := U.fibre) N rfl
  let V := fibres (model Z hv M hb hz) D.original U Z.positive serre subsets
  exact field_theorem W hg I V (hd := hd) Q H (D.schemes serre) symm

end FibreAlgebra

end BeyondBox.SpecializationFields
