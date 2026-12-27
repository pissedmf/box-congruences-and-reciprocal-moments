module

public import BeyondBox.TwistKummer.Principal
public import BeyondBox.TwistKummer.Concrete
public import BeyondBox.TwistKummer.JacobianMap
public import BeyondBox.TwistKummer.Lattice

/-!
# Pair strata from fixed schemes and a finite collection of lower strata
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments.Geometry OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistKummer.PairModel


variable {A B : ℤ} {J : Type} {proper : Set (Kummer (cubic A B)) → Prop}

/-- The algebraic classification of irreducible components. The first
three alternatives cover the diagonal, a deficient projection and the
intersection of rational conjugates. The last is a fixed resolution with
the ordinary Zariski formulation of its exceptional loci. -/
structure Decomposition (J : Type*) (proper : Set (Kummer (cubic A B)) → Prop) where
  closed : Deletions proper
  dim : J → ℕ
  locus : J → Kummer (cubic A B) → Kummer (cubic A B) → Prop
  top : J
  full : ∀ p q, locus top p q
  classify : ∀ i : J,
    (∀ p q, locus i p q → p = q) ∨
    (∃ E : Set (Kummer (cubic A B)), proper E ∧ ∀ p q, locus i p q → p ∈ E ∨ q ∈ E) ∨
    (∃ u : Finset J, (∀ j ∈ u, dim j < dim i) ∧
      ∀ p q, locus i p q → ∃ j ∈ u, locus j p q) ∨
    (∃ M : Model A B, ∀ Z : Set M.Y.X, IsClosed Z → Z ≠ Set.univ →
      ∃ u : Finset J, (∀ j ∈ u, dim j < dim i) ∧ ∀ p q, locus i p q → p ≠ q →
        (∃ y, M.Y.point y ∉ Z ∧ M.left y = p ∧ M.right y = q) ∨
          ∃ j ∈ u, locus j p q)

def Decomposition.strata (D : Decomposition J proper) :
    Strata J pairs proper projectHeight Kummer.distance where
  closed := D.closed
  dim := D.dim
  locus := D.locus
  top := D.top
  full := D.full
  classify i := by
    rcases D.classify i with h | ⟨E,hE,h⟩ | ⟨u,hu,h⟩ | ⟨M,h⟩
    · exact Or.inl ⟨∅, D.closed.empty, ∅, by simp, fun p q hp hn _ _ ↦ (hn (h p q hp)).elim⟩
    · refine Or.inl ⟨E, hE, ∅, by simp, ?_⟩
      intro p q hx _ hp hq
      exact (hq ((h p q hx).resolve_left hp)).elim
    · exact Or.inl ⟨∅, D.closed.empty, u, hu, fun p q hx _ _ _ ↦ h p q hx⟩
    · refine Or.inr ⟨M.resolve, ?_⟩
      intro U hu
      obtain ⟨Z, hz, hne, hh⟩ := (M.Y.eventually_iff (fun y ↦ y ∈ U)).mp hu
      obtain ⟨u, ht, hl⟩ := h Z hz hne
      refine ⟨u, ht, ?_⟩
      intro p q hp hn
      rcases hl p q hp hn with ⟨y,hy,h₁,h₂⟩ | h'
      · exact Or.inl ⟨y, hh y hy, h₁, h₂⟩
      · exact Or.inr h'

variable {h : 4*A^3 + 27*B^2 ≠ 0} {I : Type*} [Fintype I] {Γ : Type}

/-- Build the fixed inputs for the actual twist and pair searches.
All exponents, the count threshold and Vojta are chosen afterwards. -/
def Decomposition.inputs (D : Decomposition J proper) (curves : Curves Γ I proper)
    (lattice : ∀ d : ℤ, Squarefree d → Nonempty (FixedLattice A B d))
    (abel : Geometric.Universal h I) : Inputs pairs h I where
  J := J
  Γ := Γ
  proper := proper
  strata := D.strata
  curves := curves
  lattice d hd := (lattice d hd).elim fun L ↦ L.data hd h
  abel := abel.principle

end BeyondBox.TwistKummer.PairModel
