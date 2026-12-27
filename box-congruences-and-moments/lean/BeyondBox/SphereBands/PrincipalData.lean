module

public import BeyondBox.SphereBands.Atlas
public import BeyondBox.SphereBands.Zariski

/-!
# A presentation by regular coordinates on the resolved incidence graph
-/

@[expose] public section

noncomputable section

open Finset BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M t : ℕ} {m : Measurement d M} {T : Set (Normals k M)}

/-- A lift equipped with the regular pre-adaptation charts and the
multiplicative factorizations of the two local metrics. -/
structure PrincipalLift (Y : FixedPair) (m : Measurement d M) (I : Inverse d k M t)
    (A : Atlas k t) (C R : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M) where
  y : InteriorPoint Y.π Y.D
  hF : ℝ
  origin : Fin t
  frames : AtlasPoint A m R X w origin hF
  ample : |Y.hA y - I.height X w| ≤ C
  canonical :
    |Y.hKD y - (hF + (canonicalDegree d t : ℝ) * tupleHeight X - M * normalHeight w)| ≤ C

def PrincipalLift.toLift {Y : FixedPair} {I : Inverse d k M t} {C R : ℝ}
    {X : Fin t → Fin d → ℤ} {w : Parameters k M}
    {A : Atlas k t} (P : PrincipalLift Y m I A C R X w) {B L U : ℝ}
    (hR : 0 < R) (hw : Admissible T w L U) (hc : C ≤ B) (hb : ∀ i, (A.chart i).Bounded B) :
    Lift Y m I B R X w :=
  ⟨P.y, P.hF, _, Classical.choice (detected hR hw P.frames.positive), (P.frames.metrics hb).metrics,
    P.ample.trans hc, P.canonical.trans hc⟩

/-- Geometric hypothesis in the regular local coordinates of the sphere.
The Jacobian order of the transformed differential rows, the intersection
of the two opens and the ample distortion are all derived later. -/
structure PrincipalResolution (t : ℕ) (m : Measurement d M)
    (T : Set (Normals k M)) where
  Y : FixedPair
  empty : Y.D = ∅
  contacts : ∀ x, Y.contacts x = ∅
  compatible : AmplePresentation Y
  inverse : Inverse d k M t
  C : ℝ
  atlas : Atlas k t
  chart : ProductForm d k M t
  dominant : Dominant Y chart
  lift : ∀ (R L U : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M),
    1 ≤ R → Common R X → Admissible T w L U → chart.value X w ≠ 0 →
      ∃ P : PrincipalLift Y m inverse atlas C R X w, dominant.graph X w P.y

def PrincipalResolution.resolution (D : PrincipalResolution t m T) : Resolution t m T where
  Y := D.Y
  empty := D.empty
  contacts := D.contacts
  compatible := D.compatible
  inverse := D.inverse
  C := (D.atlas.uniform D.C).choose
  chart := D.chart
  graph := D.dominant.graph
  lift := by
    intro R L U X w hR hx hw hn
    obtain ⟨P, h⟩ := D.lift R L U X w hR hx hw hn
    have hb := (D.atlas.uniform D.C).choose_spec
    exact ⟨P.toLift (zero_lt_one.trans_le hR) hw hb.1 hb.2, h⟩
  pullback := D.dominant.pullback

def PrincipalFamily (m : Measurement d M) (T : Set (Normals k M)) : Prop :=
  ∀ t : ℕ, 3 ≤ t → Nonempty (PrincipalResolution t m T)

theorem PrincipalFamily.toResolution (h : PrincipalFamily m T) :
    ResolutionFamily m T := fun t ht => (h t ht).map PrincipalResolution.resolution

end BeyondBox.SphereBands
