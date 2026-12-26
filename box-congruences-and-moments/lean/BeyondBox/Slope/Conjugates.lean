module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Coordinate conjugation and dimension over the larger field
-/

@[expose] public section

noncomputable section

open Finset Module
open scoped Classical

namespace BeyondBox.Slope

variable {K I : Type*} [Field K] [Fintype I]

abbrev Space (K I : Type*) [Field K] := Submodule K (I → K)

def conjugate (σ : K ≃+* K) (U : Space K I) : Space K I where
  carrier := {x | σ.symm ∘ x ∈ U}
  add_mem' := by
    intro x y hx hy
    have h : σ.symm ∘ (x + y) = (σ.symm ∘ x) + (σ.symm ∘ y) := by ext i; simp
    exact show σ.symm ∘ (x + y) ∈ U by rw [h];exact U.add_mem hx hy
  zero_mem' := by
    change σ.symm ∘ (0 : I → K) ∈ U
    rw [show σ.symm ∘ (0 : I → K) = 0 by ext i; simp]
    exact U.zero_mem
  smul_mem' := by
    intro r x hx
    have h : σ.symm ∘ (r • x) = σ.symm r • (σ.symm ∘ x) := by ext i; simp
    exact show σ.symm ∘ (r • x) ∈ U by rw [h];exact U.smul_mem _ hx

omit [Fintype I] in
theorem moved (σ : K ≃+* K) (U : Space K I) {x : I → K} (hx : x ∈ U) :
    σ ∘ x ∈ conjugate σ U := by
  change σ.symm ∘ (σ ∘ x) ∈ U
  rw [show σ.symm ∘ (σ ∘ x) = x by ext i; simp]
  exact hx

def move (σ : K ≃+* K) (U : Space K I) : U →+ conjugate σ U where
  toFun x := ⟨σ ∘ x.val,moved σ _ x.property⟩
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

theorem rank_le (σ : K ≃+* K) (U : Space K I) :
    finrank K U ≤ finrank K (conjugate σ U) := by
  have h := (finBasis K U).linearIndependent.map_of_injective_injective
    σ.symm (move σ U) (by intro r hr;simpa using hr)
    (by
      intro x hx
      ext i
      have h : σ (x.val i) = 0 := congrFun (congrArg Subtype.val hx) i
      simpa using h)
    (by intro r x;ext i;simp [move])
  simpa using h.fintype_card_le_finrank

theorem rank_eq (σ : K ≃+* K) (U : Space K I) :
    finrank K (conjugate σ U) = finrank K U := by
  have h : conjugate σ.symm (conjugate σ U) = U := by
    ext x
    change σ.symm ∘ (σ ∘ x) ∈ U ↔ x ∈ U
    rw [show σ.symm ∘ (σ ∘ x) = x by ext i; simp]
  have hr := rank_le σ.symm (conjugate σ U)
  rw [h] at hr
  exact le_antisymm hr (rank_le σ U)

end BeyondBox.Slope
