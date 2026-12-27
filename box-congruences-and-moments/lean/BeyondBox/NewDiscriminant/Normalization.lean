module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import BoxMoments.Geometry.Fixed

/-!
# Ordering maps on the relative normalization and exceptional sets
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped Classical

namespace BeyondBox.NewDiscriminant.Ordering


variable {U V X Y W : Scheme.{0}} (f : U ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- Let U be the ordering cover of the open chart and Y the smooth compactification.
The morphism g records one site on the quotient. For a finite ordering map q
the given ordered lift on U extends uniquely to the normalization of Y in U. -/
theorem extend_site (q : X ⟶ W) [IsIntegralHom q]
    (g : Y ⟶ W) (u : U ⟶ X) (hu : f ≫ g = u ≫ q) :
    ∃! v : f.normalization ⟶ X, f.toNormalization ≫ v = u ∧
      v ≫ q = f.fromNormalization ≫ g := by
  let a : U ⟶ pullback g q := pullback.lift f u hu
  have ha : f = a ≫ pullback.fst g q := (pullback.lift_fst f u hu).symm
  let b := f.normalizationDesc a (pullback.fst g q) ha
  have hb : f.toNormalization ≫ b = a := f.toNormalization_normalizationDesc _ _ ha
  have hc : b ≫ pullback.fst g q = f.fromNormalization := f.normalizationDesc_comp _ _ ha
  refine ⟨b ≫ pullback.snd g q,⟨?_,?_⟩,?_⟩
  · rw [← Category.assoc,hb]
    exact pullback.lift_snd f u hu
  · rw [Category.assoc,← pullback.condition,← Category.assoc,hc]
  rintro v ⟨hv,hq⟩
  let w : f.normalization ⟶ pullback g q := pullback.lift f.fromNormalization v hq.symm
  have hw : w ≫ pullback.fst g q = f.fromNormalization :=
    pullback.lift_fst f.fromNormalization v hq.symm
  have hw' : w ≫ pullback.snd g q = v :=
    pullback.lift_snd f.fromNormalization v hq.symm
  have he : f.toNormalization ≫ w = f.toNormalization ≫ b := by
    rw [hb]
    apply pullback.hom_ext
    · rw [Category.assoc,hw,f.toNormalization_fromNormalization,← ha]
    · rw [Category.assoc,hw',hv]
      exact (pullback.lift_snd f u hu).symm
  have hwb := Scheme.Hom.normalization.hom_ext f w b (pullback.fst g q) he hw hc
  exact hw'.symm.trans (congrArg (fun t => t ≫ pullback.snd g q) hwb)

/-- All sites extend on one model, including a disconnected ordering cover. -/
theorem extend_tuple {s : ℕ} (q : X ⟶ W) [IsFinite q]
    (g : Fin s → (Y ⟶ W)) (u : Fin s → (U ⟶ X)) (hu : ∀ j, f ≫ g j = u j ≫ q) :
    ∃! v : Fin s → (f.normalization ⟶ X),
      ∀ j, f.toNormalization ≫ v j = u j ∧ v j ≫ q = f.fromNormalization ≫ g j := by
  have h := fun j => extend_site f q (g j) (u j) (hu j)
  choose v hv using fun j => (h j).exists
  refine ⟨v,hv,fun w hw => ?_⟩
  exact funext fun j => (h j).unique (hw j) (hv j)

/-- Over a smooth chart where the cover is integral as a morphism,
normalization leaves the cover unchanged. This applies on the ordinary
blowup chart, which can contain the exceptional divisor. -/
theorem unchanged (j : V ⟶ Y) [Smooth j] [IsIntegralHom (pullback.snd f j)] :
    ∃ e : pullback f j ≅ pullback f.fromNormalization j,
      e.hom ≫ pullback.snd f.fromNormalization j = pullback.snd f j := by
  let h := (pullback.snd f j).toNormalization ≫ f.normalizationPullback j
  refine ⟨asIso h,?_⟩
  change h ≫ _ = _
  unfold h
  rw [Category.assoc,f.normalizationPullback_snd,Scheme.Hom.toNormalization_fromNormalization]

/-- In particular the exceptional divisor on the chart introduces no branch there. -/
theorem etale (j : V ⟶ Y) [Smooth j] [IsFinite (pullback.snd f j)]
    [Etale (pullback.snd f j)] : Etale (pullback.snd f.fromNormalization j) := by
  obtain ⟨e,he⟩ := unchanged f j
  have h : pullback.snd f.fromNormalization j = e.inv ≫ pullback.snd f j := by
    rw [← he,Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- The image of the support of the effective difference is proper.
A section above the image of the generic point must be the generic
point itself, because the fibre is discrete. -/
theorem image_proper [IsIntegral X] (π : X ⟶ Y) [IsFinite π]
    (Z : Set X) (hz : IsClosed Z) (hproper : Z ≠ Set.univ) :
    IsClosed (π '' Z) ∧ π '' Z ≠ Set.univ := by
  refine ⟨π.isClosedMap Z hz,?_⟩
  intro he
  have hm : π (genericPoint X) ∈ π '' Z := he.symm ▸ Set.mem_univ _
  obtain ⟨x,hx,heq⟩ := hm
  have h : genericPoint X = x :=
    (π.isDiscrete_preimage_singleton (π (genericPoint X))).eq_of_specializes
      (genericPoint_specializes x) rfl heq
  have hg : genericPoint X ∈ Z := h.symm ▸ hx
  exact hproper (Set.eq_univ_of_univ_subset ((genericPoint_spec X).mem_closed_set_iff hz |>.mp hg))

/-- Avoiding a fixed proper support upstairs imposes a generic condition
on the rational points of the fixed pair downstairs. -/
theorem avoid [IsIntegral X] (B : BoxMoments.Geometry.FixedPair)
    (π : X ⟶ B.X) [IsFinite π] (Z : Set X) (hz : IsClosed Z) (hproper : Z ≠ Set.univ) :
    ∀ᶠ y in B.datum.generic, ∀ x : X, π x = B.point y → x ∉ Z := by
  obtain ⟨hc,hp⟩ := image_proper π Z hz hproper
  exact (B.eventually_iff _).mpr ⟨_,hc,hp,fun _ hy x hx hm => hy ⟨x,hm,hx⟩⟩

end BeyondBox.NewDiscriminant.Ordering
