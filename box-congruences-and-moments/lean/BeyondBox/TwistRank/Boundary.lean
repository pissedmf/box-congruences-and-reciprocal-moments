module

public import BeyondBox.TwistRank.Coincidences
public import BeyondBox.TwistRank.Atlas
public import BoxMoments.Geometry.Height

/-!
# Empty-boundary Vojta on the resolved coincidence surfaces
-/

@[expose] public section

noncomputable section

open Filter BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistRank

/-- Compatibility between the geometric exceptional loci and the
generic filter on the smooth model. A lift need only be chosen on
the double-cover locus, where the product has a rational square root. -/
structure EmptyBoundary {Y : Type*} {locus good : Y → Prop} {H : Y → ℝ}
    (pairs : Datum → Prop) (U : Surface Y locus good H) where
  model : Datum
  allowed : pairs model
  empty : ∀ y, model.count y = 0
  lift : ∀ y, locus y → model.Point
  canonical : ∀ y hy, model.canonical (lift y hy) = U.canonical y
  ample : ∀ y hy, model.ample (lift y hy) = U.ample y
  generic : ∀ p : model.Point → Prop, (∀ᶠ y in model.generic, p y) →
    ∃ Z, U.exceptional Z ∧ ∀ y (hy : locus y), y ∉ Z → p (lift y hy)

variable {pairs : Datum → Prop}

theorem EmptyBoundary.vojta {Y : Type*} {locus good : Y → Prop} {H : Y → ℝ}
    {U : Surface Y locus good H} (B : EmptyBoundary pairs U)
    (hv : Truncated pairs) : U.Vojta := by
  intro ε hε
  obtain ⟨C,hC⟩ := hv B.model B.allowed ε hε
  obtain ⟨Z,hZ,h⟩ := B.generic _ hC
  refine ⟨Z,hZ,C,?_⟩
  intro y hy he
  simpa only [B.empty,B.canonical,B.ample,zero_add] using h y hy he

variable {T K A D : Type*} {r : ℕ}

/-- One surface for each pair of cover classes, including each class
paired with itself. -/
structure Comparisons (pairs : Datum → Prop) (L : Atlas T K A D r) where
  self : ∀ k, comparison (L.chart k) (L.chart k) (fun z => z.2 ∈ (L.chart k).orbit z.1)
  distinct : ∀ k l, k ≠ l → comparison (L.chart k) (L.chart l) (fun _ => False)
  self_model : ∀ k, EmptyBoundary pairs (self k)
  distinct_model : ∀ k l h, EmptyBoundary pairs (distinct k l h)

theorem Comparisons.collisions {L : Atlas T K A D r} (U : Comparisons pairs L)
    (hv : Truncated pairs) : L.Collisions :=
  ⟨fun k => self_collisions _ (U.self k) ((U.self_model k).vojta hv),
    fun k l h => cross_collisions _ _ (U.distinct k l h) ((U.distinct_model k l h).vojta hv)⟩

end BeyondBox.TwistRank
