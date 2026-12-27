module

public import BeyondBox.TwistRank.Orbit
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Saturating transported tests and counting both primitive signs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRank

/-- Fixed choices of representatives for the lifted projective
symmetries. The sign in their composition need not be chosen coherently.
Distinct transformations have only finitely many equal values. -/
structure Symmetries (G A D : Type*) where
  twist : A → D
  H : A → ℝ
  act : Bool × G → A → A
  same : ∀ i x, twist (act i x) = twist x
  identity : ∃ i, ∀ x, act i x = x
  closed : ∀ i j, ∃ k, ∀ x, act j (act i x) = act k x
  fixed : ∀ i j, i ≠ j → {x | act i x = act j x}.Finite

namespace Symmetries

variable {G A D : Type*} [Fintype G] (U : Symmetries G A D)

def images (x : A) := univ.image fun i => U.act i x

def exceptions : Set A := {x | ∃ i j, i ≠ j ∧ U.act i x = U.act j x}

theorem finite_exceptions : U.exceptions.Finite := by
  have h : (⋃ i, ⋃ j, {x | i ≠ j ∧ U.act i x = U.act j x}).Finite := by
    refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => ?_
    by_cases he : i = j
    · simp [he]
    exact (U.fixed i j he).subset fun _ hx => hx.2
  refine h.subset ?_
  rintro x ⟨i,j,hi,hx⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,hi,hx⟩⟩

variable [Nonempty G]

def chart : Chart A D where
  twist := U.twist
  height := U.H
  order := Fintype.card G
  pos := Fintype.card_pos
  orbit := U.images
  same := by
    intro x y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact U.same i x
  upper := by
    intro x
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_bool]
  exceptional := U.finite_exceptions.toFinset
  free := by
    intro x hx
    have hi : Set.InjOn (fun i => U.act i x) (univ : Finset (Bool × G)) := by
      intro i _ j _ he
      by_contra hne
      exact hx (U.finite_exceptions.mem_toFinset.mpr ⟨i,j,hne,he⟩)
    rw [images,card_image_iff.mpr hi,card_univ,Fintype.card_prod,Fintype.card_bool]

def saturate (S : Finset A) := S.biUnion U.images

theorem stable (S : Finset A) (x : A) (hx : x ∈ U.saturate S) :
    U.chart.orbit x ⊆ U.saturate S := by
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  intro y hy
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,hk⟩ := U.closed i j
  exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨k,mem_univ _,(hk a).symm⟩⟩

theorem labels_saturate (S : Finset A) :
    U.chart.labels (U.saturate S) = S.image U.twist := by
  ext d
  constructor
  · intro hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,hx⟩ := mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨y,hy,(U.same i y).symm⟩
  · intro hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨i,hi⟩ := U.identity
    exact mem_image.mpr ⟨x,mem_biUnion.mpr ⟨x,hx,mem_image.mpr
      ⟨i,mem_univ _, hi _⟩⟩,rfl⟩

end Symmetries
end BeyondBox.TwistRank
