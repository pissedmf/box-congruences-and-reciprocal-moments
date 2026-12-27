module

public import BeyondBox.TwistRank.Atlas

/-!
# Membership identities at the generic label type
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- These statements specialize using the same decision procedures as
the generic atlas and finite-support definitions. -/
theorem label_image {A D : Type*} {s : Finset A} {f : A → D} {d : D} :
    d ∈ s.image f ↔ ∃ x ∈ s, f x = d := mem_image

theorem label_union {D : Type*} {s t : Finset D} {d : D} :
    d ∈ s ∪ t ↔ d ∈ s ∨ d ∈ t := mem_union

theorem label_difference {D : Type*} {s t : Finset D} {d : D} :
    d ∈ s \ t ↔ d ∈ s ∧ d ∉ t := mem_sdiff

theorem label_join {A D : Type*} {s : Finset A} {V : A → Finset D} {d : D} :
    d ∈ s.biUnion V ↔ ∃ x ∈ s, d ∈ V x := mem_biUnion

end BeyondBox.TwistRank
