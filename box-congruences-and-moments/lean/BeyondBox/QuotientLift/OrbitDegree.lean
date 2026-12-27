module

public import BeyondBox.QuotientLift.Quadratic

/-!
# The degree of each stabilizer field
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open IntermediateField

variable {G J I Γ U : Type*} [Group G] [Group J] [Group Γ]
variable {D : Coordinates G J I}

namespace Coordinates.Chart

/-- The actual indices in one orbit form the left coset space. -/
theorem index_eq {q : Γ →* J} (C : D.Chart q U) (u : U) :
    (C.stabilizer u).index = Nat.card {i : I // C.index i = u} := by
  let H := C.stabilizer u
  let V := {i : I // C.index i = u}
  let t (i : V) : Γ ⧸ H := C.t i.val
  have he (s r : Γ) : (s : Γ ⧸ H) = r ↔
      D.act q s (C.base u) = D.act q r (C.base u) := by
    rw [QuotientGroup.eq]
    change D.act q (s⁻¹ * r) (C.base u) = C.base u ↔ _
    have hx : D.act q s (D.act q (s⁻¹ * r) (C.base u)) = D.act q r (C.base u) := by
      rw [← act_mul,mul_inv_cancel_left]
    exact ⟨fun h ↦ (congrArg (D.act q s) h.symm).trans hx,
      fun h ↦ (D.act q s).injective (hx.trans h.symm)⟩
  have hi (i : V) : D.act q (C.t i.val) (C.base u) = i.val := by
    have h := C.trans i.val
    rwa [i.property] at h
  have hi' : Injective t := by
    intro i j hij
    exact Subtype.ext ((hi i).symm.trans (((he _ _).mp hij).trans (hi j)))
  have hs : Surjective t := by
    intro z
    obtain ⟨s,rfl⟩ := QuotientGroup.mk_surjective z
    let i : V := ⟨D.act q s (C.base u), (C.fixed _ _).trans (C.index_base u)⟩
    exact ⟨i,(he _ _).mpr (hi i)⟩
  rw [Subgroup.index_eq_card]
  exact (Nat.card_congr (Equiv.ofBijective t ⟨hi',hs⟩)).symm

/-- The degree-normalized scale for the weighted sieve is exactly the
one indexed by the orbit size. -/
theorem degree {q : ΓQ →* J} (C : D.Chart q U) (u : U) (hq : OpenKernel q) :
    Module.finrank ℚ (C.orbitField u) = Nat.card {i : I // C.index i = u} := by
  have := closure_galois
  have ho := Subgroup.isOpen_mono (C.stabilizer_contains u) (kernel_open hq)
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,orbitField,
    recover_subgroup _ ho,C.index_eq]

end Coordinates.Chart
end BeyondBox.QuotientLift
