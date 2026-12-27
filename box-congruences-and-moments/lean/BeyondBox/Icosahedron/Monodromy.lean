module

public import BeyondBox.Icosahedron.Action
public import BeyondBox.Icosahedron.Critical

/-!
# The group of a specialization of sufficiently large order
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron


variable {K : Type*} [Field K]

theorem monodromy_of_order (u v : K) (h2 : (2 : K) ≠ 0) (hF : F u v ≠ 0)
    (hc : 15 ≤ Nat.card (fPoly u v).Gal) :
    ∃ e : Fin 5 ≃ (fPoly u v).rootSet (fPoly u v).SplittingField,
      (rootAction e).range = alternatingGroup (Fin 5) := by
  have hs := separable_f u v hF
  have hd := fPoly_deg u v
  let e := numbering hs hd
  refine ⟨e, rootAction_full e
    (rootAction_even e hs (fPoly_monic _ _) hd h2 hF ?_) hc⟩
  rw [map_fPoly, discr_f, map_F]

end BeyondBox.Icosahedron
