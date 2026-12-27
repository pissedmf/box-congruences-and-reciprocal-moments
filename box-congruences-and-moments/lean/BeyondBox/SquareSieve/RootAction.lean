module

public import BeyondBox.SquareSieve.Contact
public import BeyondBox.SquareSieve.Reduction
public import BeyondBox.SquareSieve.Reality
public import BeyondBox.SquareSieve.Specialization

/-!
# The local specialization argument for the actual labelled roots
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

/-- The representation acts on the actual quintic roots. At a simple
contact its inertia is the same quadratic quotient as the square root
of a uniformizer, and at an even contact its inertia is trivial. -/
theorem RootRamification.specializations {v : PrimePlaces} (hr : RootRamification v) :
    HasSpecializations v.data := by
  intro x hd hR
  obtain ⟨L⟩ := labels hd hR
  refine ⟨L.rep,L.opened,L.small_orders hd,L.real,?_,?_,?_⟩
  · intro p hp _ h
    let := v.residue p hp
    exact L.unramified (A := v.v p) hd h
  · intro p hp _ _ h _
    let := v.residue p hp
    exact L.unramified (A := v.v p) hd h
  · intro p hp h5 hs _ j hj _ hdiv hex
    let := v.residue p hp
    exact L.contact (A := v.v p) hp h5 hd hs (hr _ hp h5) hj hdiv hex

end BeyondBox.SquareSieve
