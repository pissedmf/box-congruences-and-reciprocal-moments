module

public import BeyondBox.QuotientLift.Automorphisms
public import BeyondBox.QuotientLift.Factors

/-!
# Constructing coordinate data for any extension
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

variable {G J I : Type*} [Group G] [Group J]

namespace Factors

variable (π : G →* J) (e : (I → A5) ≃* π.ker)

/-- Transport conjugation to the chosen simple factors of the kernel. -/
def conjugation : G →* MulAut (I → A5) := MonoidHom.mk'
  (fun g ↦ e.trans ((MulAut.conjNormal g).trans e.symm)) fun g h ↦ by
  apply DFunLike.ext
  intro x
  change e.symm (MulAut.conjNormal (g * h) (e x)) =
    e.symm (MulAut.conjNormal g (e (e.symm (MulAut.conjNormal h (e x)))))
  rw [e.apply_symm_apply, map_mul]
  rfl

lemma conjugation_ker (x : I → A5) :
    conjugation π e (e x : G) = MulAut.conj x := by
  apply DFunLike.ext
  intro y
  change e.symm (MulAut.conjNormal (e x : G) (e y)) = x * y * x⁻¹
  apply e.injective
  rw [e.apply_symm_apply, map_mul, map_mul, map_inv]
  exact Subtype.ext (MulAut.conjNormal_apply _ _)

variable [Finite I]

lemma move_congr {g h : G} (he : π g = π h) :
    move (conjugation π e g) = move (conjugation π e h) := by
  have hk : g⁻¹ * h ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  obtain ⟨x,hx⟩ := e.surjective ⟨_,hk⟩
  have he' : (e x : G) = g⁻¹ * h := congrArg Subtype.val hx
  have ht := move_inner x
  rw [← conjugation_ker π e, he', map_mul, map_inv, map_mul, map_inv] at ht
  exact inv_mul_eq_one.mp ht

/-- The action on simple factors descends to the quotient. -/
def quotientAction (hπ : Surjective π) : J →* Perm I :=
  MonoidHom.mk' (fun j ↦ move (conjugation π e (surjInv hπ j))) fun j k ↦ by
    rw [← map_mul, ← map_mul]
    apply move_congr
    rw [map_mul, surjInv_eq hπ, surjInv_eq hπ, surjInv_eq hπ]

lemma quotientAction_apply (hπ : Surjective π) (g : G) :
    quotientAction π e hπ (π g) = move (conjugation π e g) :=
  move_congr π e (surjInv_eq hπ _)

/-- Construct all the coordinate data from an arbitrary group extension.
The action and root permutations are determined by conjugation. -/
def coordinates (hπ : Surjective π) : Coordinates G J I := by
  let E := MulEquiv.ofBijective Five.conjugate Five.conjugate_bijective
  refine {
    π := π
    onto := hπ
    action := quotientAction π e hπ
    p := fun g i ↦ E.symm (component (conjugation π e g) i)
    mul := ?_
    inc := π.ker.subtype.comp e.toMonoidHom
    proj_inc := fun x ↦ (e x).property
    p_inc := ?_
    ker := ?_ }
  · intro g h i
    rw [map_mul, quotientAction_apply, component_mul, map_mul]
  · intro x i
    change E.symm (component (conjugation π e (e x : G)) i) = (x i : FivePerm)
    rw [conjugation_ker, component_inner]
    apply E.injective
    rw [E.apply_symm_apply]
    exact DFunLike.ext _ _ fun y ↦ Subtype.ext (MulAut.conjNormal_apply _ _).symm
  · intro g hg
    obtain ⟨x,hx⟩ := e.surjective ⟨g,hg⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end Factors
end BeyondBox.QuotientLift
