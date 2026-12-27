module

public import BeyondBox.SphereBands.Dense
public import BoxMoments.Geometry.Fixed

/-!
# The exceptional form on a dominant principal chart
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands


open BoxMoments.Geometry

variable {d k M t : ℕ}

namespace ProductForm

def atPoint (F : ProductForm d k M t) (x : Fin t → Fin d → ℂ)
    (w : Fin k × Fin M → ℂ) : ℂ :=
  aeval (join (Function.uncurry x) w) F.P

theorem mul_atPoint (F G : ProductForm d k M t) (x : Fin t → Fin d → ℂ)
    (w : Fin k × Fin M → ℂ) :
    (F.product G).atPoint x w = F.atPoint x w * G.atPoint x w :=
  map_mul _ _ _

/-- Complex points of the principal chart before projective quotient.
One scaling acts on the entire tuple of sites. -/
structure Patch (F : ProductForm d k M t) where
  x : Fin t → Fin d → ℂ
  w : Fin k × Fin M → ℂ
  equal : ∃ u, ∀ i, x i ∈ level u
  good : F.atPoint x w ≠ 0

variable {F : ProductForm d k M t}

/-- Open sets are unions of principal rational opens in this chart.
The test functions need only be homogeneous in the tuple variables,
because we are using representatives of the normals. -/
def Patch.openSet (s : Set F.Patch) : Prop :=
  ∀ p ∈ s, ∃ G : ProductForm d k M t, G.atPoint p.x p.w ≠ 0 ∧
    ∀ q : F.Patch, G.atPoint q.x q.w ≠ 0 → q ∈ s

instance (F : ProductForm d k M t) : TopologicalSpace F.Patch where
  IsOpen := Patch.openSet
  isOpen_univ p _ := ⟨F, p.good, fun _ _ => Set.mem_univ _⟩
  isOpen_inter := by
    intro s u hs hu p hp
    obtain ⟨A, ha, hA⟩ := hs p hp.1
    obtain ⟨B, hb, hB⟩ := hu p hp.2
    refine ⟨A.product B, ?_, ?_⟩
    · rw [mul_atPoint]
      exact mul_ne_zero ha hb
    intro q h
    rw [mul_atPoint, mul_ne_zero_iff] at h
    exact ⟨hA q h.1, hB q h.2⟩
  isOpen_sUnion := by
    intro s hs p hp
    obtain ⟨u, hu, h⟩ := Set.mem_sUnion.mp hp
    obtain ⟨G, hg, hG⟩ := hs u hu p h
    exact ⟨G, hg, fun q hq => Set.mem_sUnion.mpr ⟨u, hu, hG q hq⟩⟩

end ProductForm

/-- The support map of the inverse on a dominant rational chart of
the resolution, evaluated on all geometric points of the chart. -/
structure Dominant (Y : FixedPair) (F : ProductForm d k M t) where
  inv : F.Patch → Y.X
  continuous : Continuous inv
  dense : DenseRange inv

namespace Dominant

variable {Y : FixedPair} {F : ProductForm d k M t} (A : Dominant Y F)

def graph (X : Fin t → Fin d → ℤ) (w : Parameters k M)
    (y : InteriorPoint Y.π Y.D) : Prop :=
  ∃ p : F.Patch, p.x = (fun i j => (X i j : ℂ)) ∧
    p.w = (fun j => (w j : ℂ)) ∧ A.inv p = Y.point y

/-- Pulling back a proper exceptional set produces a form over the
ground field that is proper on the equal-norm product. -/
theorem pullback (Z : Set Y.X) (hz : IsClosed Z) (hn : Z ≠ Set.univ) :
    ∃ G : ProductForm d k M t, ∀ X w y, A.graph X w y → Y.point y ∈ Z → G.value X w = 0 := by
  have he : ∃ p : F.Patch, A.inv p ∉ Z := by
    by_contra! h
    apply hn
    have h' : Set.range A.inv ⊆ Z := by
      rintro _ ⟨p, rfl⟩
      exact h p
    exact Set.eq_univ_of_forall fun y => closure_minimal h' hz (A.dense y)
  obtain ⟨p, hp⟩ := he
  have ho : ProductForm.Patch.openSet (A.inv ⁻¹' Zᶜ) :=
    hz.isOpen_compl.preimage A.continuous
  obtain ⟨G, _, hG⟩ := ho p hp
  refine ⟨G, ?_⟩
  rintro X w y ⟨q, hq, hw, hy⟩ h
  by_contra hg
  apply hG q _ (show A.inv q ∈ Z from hy.symm ▸ h)
  rw [hq, hw]
  exact hg

end Dominant

end BeyondBox.SphereBands
