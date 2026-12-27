module

public import BeyondBox.Size.Lift
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Counting residue degrees by lifting independent families
-/

@[expose] public section

noncomputable section

open Finset Module BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] (D : Scale K) (P A : Subfield K)

/-- The residual degree is bounded by the generic extension degree.
The subspace is the generic field before completion. -/
theorem residue_degree [Algebra (ground D P) (ground D A)]
    [IsScalarTower (ground D P) (ground D A) D.Res]
    [FiniteDimensional (ground D P) (ground D A)]
    (S : Submodule P K) [Module.Finite P S]
    (hs : ∀ x : ground D A, (x : D.Res) ∈ reduction D P S) :
    finrank (ground D P) (ground D A) ≤ finrank P S := by
  let F := ground D P
  let L := ground D A
  let f := (IsScalarTower.toAlgHom F L D.Res).toLinearMap
  have hf : Function.Injective f := (IsScalarTower.toAlgHom F L D.Res).injective
  let b := Module.finBasis F L
  have h := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hf)
  simpa only [Fintype.card_fin] using Size.rank D P S _ h (fun j => hs (b j))

end BeyondBox.FibreFamily
