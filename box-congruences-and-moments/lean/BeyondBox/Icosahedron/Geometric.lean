module

public import BeyondBox.Icosahedron.RationalPoint
public import BeyondBox.Icosahedron.Monodromy

/-!
# The geometric Galois group of the quintic over the parameter line
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


variable {K : Type*} [Field K]

/-- The full geometric group, including all good residue characteristics.
Only B and the characteristics two and three are excluded. -/
theorem geometric_group (E : Type*) [Field E] [Algebra K[X] E] [IsFractionRing K[X] E]
    [IsAlgClosed K] (u : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hB : B₀ u ≠ 0) :
    let p := fPoly (algebraMap K[X] E (C u)) (algebraMap K[X] E X)
    ∃ e : Fin 5 ≃ p.rootSet p.SplittingField,
      (rootAction e).range = alternatingGroup (Fin 5) := by
  have h : (2 : E) ≠ 0 := by
    have hi := (algebraMap K[X] E).comp C
    simpa [map_ofNat] using (map_ne_zero hi).mpr h2
  exact monodromy_of_order _ _ h (generic_F_ne_zero E u h3) (generic_gal_lower E u h3 hB)

end BeyondBox.Icosahedron
