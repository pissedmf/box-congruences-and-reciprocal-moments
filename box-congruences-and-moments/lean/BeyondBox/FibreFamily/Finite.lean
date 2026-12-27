module

public import BeyondBox.FibreFamily.Rank
public import BeyondBox.FibreFamily.Hilbert
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Finiteness of the generic projection and of the residue extension
-/

@[expose] public section

noncomputable section

open Finset Module Cardinal BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A P : Subfield K}
  {S T : Submodule P K} {d : ℕ}

theorem finite_of_bound {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (n : ℕ) (h : ∀ f : Fin (n+1) → V, LinearIndependent F f → n+1 ≤ n) :
    Module.Finite F V := by
  apply Module.rank_lt_aleph0_iff.mp
  by_contra! hn
  have h₁ : ((n+1:ℕ):Cardinal) ≤ Module.rank F V :=
    (Cardinal.natCast_lt_aleph0.trans_le hn).le
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_rank h₁
  exact (Nat.lt_succ_self n).not_ge (h f hf)

def Hilbert.restrict (H : Hilbert S d) (h : T ≤ S) : Hilbert T d where
  F := H.F
  coordinates := H.coordinates
  sections := H.sections
  multiply := H.multiply
  clear n x := H.clear n (fun i => ⟨x i,h (x i).property⟩)
  growth := H.growth

theorem Hilbert.finite_projection (H : Hilbert S d) : Module.Finite P S := by
  apply finite_of_bound d
  intro f hf
  let x (i) := (f i : K)
  let T := Submodule.span P (Set.range x)
  have ht : T ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (f i).property)
  have : Module.Finite P T := Module.Finite.span_of_finite _ (Set.finite_range _)
  let y (i) : T := ⟨x i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hy : LinearIndependent P y :=
    LinearIndependent.of_comp (Submodule.inclusion ht) hf
  simpa only [Fintype.card_fin] using hy.fintype_card_le_finrank.trans (H.restrict ht).projection

theorem finite_residue [Algebra (ground D P) (ground D A)]
    [IsScalarTower (ground D P) (ground D A) D.Res]
    (H : Hilbert S d) (hs : ∀ x : ground D A, (x : D.Res) ∈ reduction D P S) :
    FiniteDimensional (ground D P) (ground D A) := by
  have := H.finite_projection
  apply finite_of_bound (finrank P S)
  intro f hf
  let g := (IsScalarTower.toAlgHom (ground D P) (ground D A) D.Res).toLinearMap
  have hg : Function.Injective g :=
    (IsScalarTower.toAlgHom (ground D P) (ground D A) D.Res).injective
  have h := hf.map' g (LinearMap.ker_eq_bot.mpr hg)
  simpa only [Fintype.card_fin] using Size.rank D P S _ h (fun j => hs (f j))

end BeyondBox.FibreFamily
