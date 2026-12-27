module

public import BeyondBox.SpecializationFields.Algebras
public import Mathlib.Data.Fintype.Perm

/-!
# Monodromy on sheets and on their bijections
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SpecializationFields

namespace FibreAlgebra

variable {m : ℕ} {τ H α : Type*} [Group H]

abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

variable {A B : FibreAlgebra}

/-- An enumeration of the geometric fibre transports its Galois action to
the standard m-element set. -/
def actionOnEmbeddings {k T L : Type*} [Field k] [CommRing T] [Field L]
    [Algebra k T] [Algebra k L] (u : (T →ₐ[k] L) ≃ Fin m) : (L ≃ₐ[k] L) →* Perm m where
  toFun σ := (u.symm.trans (AlgEquiv.arrowCongr AlgEquiv.refl σ)).trans u
  map_one' := by
    apply Equiv.ext
    intro i
    change u (u.symm i) = i
    exact u.apply_symm_apply i
  map_mul' σ δ := by
    apply Equiv.ext
    intro i
    simp only [Equiv.Perm.mul_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl

theorem on_embeddings {k T L : Type*} [Field k] [CommRing T] [Field L]
    [Algebra k T] [Algebra k L] (u : (T →ₐ[k] L) ≃ Fin m) (σ : L ≃ₐ[k] L) (i : Fin m) :
    actionOnEmbeddings u σ i = u (σ.toAlgHom.comp (u.symm i)) := rfl

def sheetAction (u : A.Sheet ≃ Fin m) := actionOnEmbeddings u

theorem sheetAction_apply (u : A.Sheet ≃ Fin m) (σ : Absolute) (i : Fin m) :
    sheetAction u σ i = u (σ.toAlgHom.comp (u.symm i)) := rfl

def equivalentAt (a : H →* Perm m) (i j : Fin m) : Prop := ∃ g, a g i = j

theorem orbit_equivalence (a : H →* Perm m) : Equivalence (equivalentAt a) := by
  constructor
  · intro i
    exact ⟨1, by simp⟩
  · rintro i j ⟨g,rfl⟩
    exact ⟨g⁻¹, by simp⟩
  · rintro i j k ⟨g,rfl⟩ ⟨h,rfl⟩
    exact ⟨h*g, by rw [map_mul]; rfl⟩

theorem sheet_transitive (u : A.Sheet ≃ Fin m) (hm : 0 < m) :
    connected A.label ↔ ∀ i j, equivalentAt (sheetAction u) i j := by
  rw [A.transitive_iff ⟨u.symm ⟨0,hm⟩⟩]
  constructor
  · intro h i j
    obtain ⟨σ,he⟩ := h (u.symm i) (u.symm j)
    exact ⟨σ,by rw [sheetAction_apply,he,u.apply_symm_apply]⟩
  intro h f g
  obtain ⟨σ,he⟩ := h (u f) (u g)
  rw [sheetAction_apply,u.symm_apply_apply] at he
  exact ⟨σ,u.injective he⟩

def hasFixed (a : H →* Equiv.Perm α) : Prop := ∃ e, ∀ g, a g e = e

/-- The isomorphism cover acts on every bijection, with no chosen group
marking to restrict the permutations. -/
def bijections (a b : H →* Perm m) : H →* Equiv.Perm (Perm m) where
  toFun g := Equiv.equivCongr (a g) (b g)
  map_one' := by
    rw [map_one,map_one]
    exact Equiv.equivCongr_refl
  map_mul' g h := by
    rw [map_mul,map_mul]
    rfl

theorem fixed_bijection_iff (a b : H →* Perm m) :
    hasFixed (bijections a b) ↔ ∃ e : Perm m, ∀ g i, e (a g i) = b g (e i) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun g i => ?_⟩
    have he := Equiv.congr_fun (h g) (a g i)
    change b g (e ((a g).symm (a g i))) = e (a g i) at he
    rwa [Equiv.symm_apply_apply,eq_comm] at he
  rintro ⟨e,h⟩
  refine ⟨e,fun g => ?_⟩
  apply Equiv.ext
  intro i
  change b g (e ((a g).symm i)) = e i
  rw [← h,Equiv.apply_symm_apply]

theorem fixed_of_label (u : A.Sheet ≃ Fin m) (v : B.Sheet ≃ Fin m) (h : A.label = B.label) :
    hasFixed (bijections (sheetAction u) (sheetAction v)) := by
  obtain ⟨e,he⟩ := relabel h
  apply (fixed_bijection_iff _ _).mpr
  refine ⟨(u.symm.trans e).trans v,?_⟩
  intro σ i
  simp only [Equiv.trans_apply,sheetAction_apply,Equiv.symm_apply_apply,he]

structure Numbered (τ : Type*) (m : ℕ) where
  fibre : τ → FibreAlgebra
  sheets : ∀ x, (fibre x).Sheet ≃ Fin m

def Numbered.labels (A : Numbered τ m) (x : τ) := (A.fibre x).label

def Numbered.action (A : Numbered τ m) (x : τ) := sheetAction (A.sheets x)

/-- A generic permutation representation and its specializations. H may
be the generic absolute Galois group or a finite monodromy quotient. -/
structure FamilyAction (H τ α : Type*) [Group H] where
  generic : H →* Equiv.Perm α
  fibre : τ → Absolute →* Equiv.Perm α

/-- Serre's height estimate for the supplied class of fixed finite covers
of the unbranched open. The same input serves the subset and isomorphism covers. -/
def Serre (ht : τ → ℝ) (valid : ∀ α : Type, FamilyAction H τ α → Prop) : Prop :=
  ∀ (α : Type) [Finite α] (W : FamilyAction H τ α), valid α W → ¬hasFixed W.generic →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℝ, 1 ≤ P → ∀ S : Finset τ,
      (∀ x ∈ S, ht x ≤ P ∧ hasFixed (W.fibre x)) → (S.card : ℝ) ≤ C * P

end FibreAlgebra

end BeyondBox.SpecializationFields
