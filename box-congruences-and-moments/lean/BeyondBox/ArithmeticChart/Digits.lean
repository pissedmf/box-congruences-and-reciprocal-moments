module

public import BeyondBox.BaseCase.Structured
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Representing a subgroup by boundedly many independent digits
-/

@[expose] public section

noncomputable section

open Finset Module BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Extend by sides of length one. The value of a padded digit is forced
to be zero. This works for an empty domain and for an empty codomain. -/
theorem pad_grid (s : Widths I) (e : I ↪ J) :
    ∃ w : Widths J, Set.BijOn (fun x : J → ℤ => x ∘ e) w.grid s.grid := by
  let w : Widths J := {
    side := Function.extend e s.side (fun _ => 1)
    pos := by
      intro j
      by_cases h : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := h
        rw [e.injective.extend_apply]
        exact s.pos i
      · rw [Function.extend_apply' _ _ _ h]
        exact Nat.zero_lt_one
  }
  have hi (i : I) : w.side (e i) = s.side i := e.injective.extend_apply s.side (fun _ => 1) i
  have he (j : J) (h : ¬ ∃ i, e i = j) : w.side j = 1 :=
    Function.extend_apply' s.side (fun _ => 1) j h
  refine ⟨w,?_,?_,?_⟩
  · intro x hx
    apply (s.mem_grid _).mpr
    intro i
    have ht := (w.mem_grid _).mp hx (e i)
    rw [hi] at ht
    exact ht
  · intro x hx y hy hxy
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      exact congrFun hxy i
    · have hx' := (w.mem_grid _).mp hx j
      have hy' := (w.mem_grid _).mp hy j
      rw [he j h] at hx' hy'
      omega
  · intro y hy
    refine ⟨Function.extend e y (fun _ => 0),?_,funext fun i => e.injective.extend_apply _ _ i⟩
    apply (w.mem_grid _).mpr
    intro j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      rw [hi,e.injective.extend_apply]
      exact (s.mem_grid _).mp hy i
    · rw [he j h,Function.extend_apply' _ _ _ h]
      simp

variable {p : ℕ} [Fact p.Prime]

theorem field_digits (I : Type*) [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :
    ∃ s : Widths I, Set.BijOn (fun (x : I → ℤ) i => (x i : ZMod p)) s.grid Set.univ := by
  let s : Widths I := ⟨fun _ => p,fun _ => NeZero.pos p⟩
  refine ⟨s,fun _ _ => Set.mem_univ _,?_,?_⟩
  · intro x hx y hy hxy
    funext i
    have hx' : 0 ≤ x i ∧ x i < p := (s.mem_grid _).mp hx i
    have hy' : 0 ≤ y i ∧ y i < p := (s.mem_grid _).mp hy i
    have he : ((x i : ZMod p).val : ℤ) = (y i : ZMod p).val :=
      congrArg (fun z : ZMod p => (z.val : ℤ)) (congrFun hxy i)
    rwa [ZMod.val_intCast,ZMod.val_intCast,Int.emod_eq_of_lt hx'.1 hx'.2,
      Int.emod_eq_of_lt hy'.1 hy'.2] at he
  · intro y _
    refine ⟨fun i => ((y i).val : ℤ),?_,funext fun i => ?_⟩
    · apply (s.mem_grid _).mpr
      intro i
      exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (y i).val_lt⟩
    · simp

theorem subgroup_digits (H : AddSubgroup (I → ZMod p)) :
    ∃ (s : Widths I) (u : (I → ℤ) →+ H), Set.BijOn u s.grid Set.univ := by
  let V := AddSubgroup.toZModSubmodule p H
  let J := Fin (finrank (ZMod p) V)
  have hJ : Fintype.card J ≤ Fintype.card I := by
    rw [Fintype.card_fin]
    exact (Submodule.finrank_le V).trans (finrank_pi (ZMod p)).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hJ
  obtain ⟨s,hs⟩ := field_digits J p
  obtain ⟨w,hw⟩ := pad_grid s e
  let b := (Module.finBasis (ZMod p) V).equivFun.symm
  let u : (I → ℤ) →+ H := {
    toFun := fun x => b (fun j => (x (e j) : ZMod p))
    map_zero' := by
      change b (fun j => (((0 : I → ℤ) (e j)) : ZMod p)) = 0
      simp
      rfl
    map_add' := by
      intro x y
      change b (fun j => ((x+y) (e j) : ZMod p)) =
        b (fun j => (x (e j) : ZMod p)) + b (fun j => (y (e j) : ZMod p))
      rw [← map_add]
      congr 1
      funext j
      simp
  }
  have hb : Set.BijOn b Set.univ Set.univ :=
    ⟨fun _ _ => Set.mem_univ _,b.injective.injOn,fun y _ => by
      obtain ⟨x,rfl⟩ := b.surjective y
      exact ⟨x,Set.mem_univ _,rfl⟩⟩
  exact ⟨w,u,hb.comp (hs.comp hw)⟩

end BeyondBox.ArithmeticChart
