module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Set.Card

/-!
# Selecting the projected coordinates before extending to a full basis
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FibreFamily

variable {ι L : Type} [Finite ι] [Field L]

def coordinateRank (k : Type) [Field k] [Algebra k L] (x : ι → L) : ℕ :=
  ((AlgebraicIndependent.matroid k L).eRk (Set.range x)).toNat

theorem select (k : Type) [Field k] [Algebra k L] (x : ι → L) (p : ι → Prop) :
    ∃ f : Fin (coordinateRank k x) → ι, AlgebraicIndependent k (x ∘ f) ∧
      coordinateRank k (fun i : {i // p i} => x i) ≤
        (univ.filter (fun j => p (f j))).card := by
  let M := AlgebraicIndependent.matroid k L
  let z (i : {i // p i}) := x i
  have hz : Set.range z ⊆ Set.range x := by
    rintro _ ⟨i,rfl⟩
    exact Set.mem_range_self i.val
  obtain ⟨I,J,hI,hJ,hIJ⟩ := M.exists_isBasis_subset_isBasis hz (Set.subset_univ _)
  let := ((Set.finite_range x).subset hJ.subset).fintype
  let := ((Set.finite_range z).subset hI.subset).fintype
  have hn : Fintype.card J = coordinateRank k x := by
    rw [Set.fintypeCard_eq_ncard,Set.ncard_def,hJ.encard_eq_eRk]
    rfl
  let e := Fintype.equivFinOfCardEq hn
  have hrep (i : J) : ∃ a, x a = i.val ∧ (i.val ∈ I → p a) := by
    by_cases hi : i.val ∈ I
    · obtain ⟨a,ha⟩ := hI.subset hi
      exact ⟨a,ha,fun _ => a.property⟩
    obtain ⟨a,ha⟩ := hJ.subset i.property
    exact ⟨a,ha,fun h => False.elim (hi h)⟩
  choose g hg hp using hrep
  let f := g ∘ e.symm
  refine ⟨f,?_,?_⟩
  · have hj : AlgebraicIndependent k ((↑) : J → L) := hJ.indep
    have he : x ∘ f = ((↑) : J → L) ∘ e.symm := funext fun j => hg (e.symm j)
    rw [he]
    exact hj.comp _ e.symm.injective
  let q (i : I) : J := ⟨_,hIJ i.property⟩
  let S := univ.filter (fun j => p (f j))
  have hS (i : I) : e (q i) ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [f,Function.comp_apply,Equiv.symm_apply_apply]
    exact hp _ i.property
  let v (i : I) : S := ⟨_,hS i⟩
  have hinj : Function.Injective v := by
    intro a b he
    have he' : e (q a) = e (q b) := congrArg Subtype.val he
    exact Subtype.ext (congrArg (fun c : J => c.val) (e.injective he'))
  have hm := Fintype.card_le_of_injective v hinj
  rw [Fintype.card_coe,Set.fintypeCard_eq_ncard,Set.ncard_def,hI.encard_eq_eRk] at hm
  exact hm

end BeyondBox.FibreFamily
