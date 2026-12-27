module

public import BeyondBox.TwistKummer.Resolution

/-!
# Uniform repulsion by dimension descent on the exceptional pairs
-/

@[expose] public section

noncomputable section

open Finset Filter Real BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.TwistKummer

variable {S J : Type*} {pairs : Datum → Prop} {height : S → ℝ} {δ : S → S → ℝ}
  {proper : Set S → Prop}

/-- The deleted locus is allowed to be the rational trace of any proper
closed subset. No nonemptiness assumption on its complement in S(ℚ) is needed. -/
structure Deletions (proper : Set S → Prop) : Prop where
  empty : proper ∅
  union : ∀ {A B}, proper A → proper B → proper (A ∪ B)

/-- A fixed part of S × S has been treated at slope ρ. -/
def Separated (proper : Set S → Prop) (height : S → ℝ) (δ : S → S → ℝ) (ρ : ℝ)
    (V : S → S → Prop) : Prop :=
  ∃ E : Set S, proper E ∧ ∃ C : ℝ, ∀ p q, V p q → p ≠ q → p ∉ E → q ∉ E →
    -log (δ p q) ≤ ρ * (height p + height q) + C

namespace Separated

variable {ρ : ℝ} {V W : S → S → Prop}

theorem mono (h : Separated proper height δ ρ V)
    (h' : ∀ p q, W p q → p ≠ q → V p q) : Separated proper height δ ρ W := by
  obtain ⟨E, he, C, hc⟩ := h
  exact ⟨E, he, C, fun p q hw hn ↦ hc p q (h' p q hw hn) hn⟩

theorem union (d : Deletions proper) (h : Separated proper height δ ρ V)
    (h' : Separated proper height δ ρ W) :
    Separated proper height δ ρ (fun p q ↦ V p q ∨ W p q) := by
  obtain ⟨E, he, C, hc⟩ := h
  obtain ⟨F, hf, D, hd⟩ := h'
  refine ⟨E ∪ F, d.union he hf, max C D, ?_⟩
  intro p q hv hn hp hq
  rcases hv with hV | hW
  · exact (hc p q hV hn (fun h ↦ hp (.inl h)) (fun h ↦ hq (.inl h))).trans
      (add_le_add_right (le_max_left _ _) _)
  · exact (hd p q hW hn (fun h ↦ hp (.inr h)) (fun h ↦ hq (.inr h))).trans
      (add_le_add_right (le_max_right _ _) _)

theorem family (d : Deletions proper) {u : Finset J} {L : J → S → S → Prop}
    (h : ∀ j ∈ u, Separated proper height δ ρ (L j)) :
    Separated proper height δ ρ (fun p q ↦ ∃ j ∈ u, L j p q) := by
  induction u using Finset.induction_on with
  | empty => exact ⟨∅, d.empty, 0, fun _ _ h ↦ by simp at h⟩
  | @insert j u _ ih =>
    have hrest := ih fun k hk ↦ h k (mem_insert_of_mem hk)
    apply (union d (h j (mem_insert_self _ _)) hrest).mono
    rintro p q ⟨k, hk, ht⟩ _
    rcases mem_insert.mp hk with rfl | he
    · exact Or.inl ht
    · exact Or.inr ⟨k, he, ht⟩

end Separated

/-- On a dominant geometrically integral component, a generic condition
upstairs misses at most finitely many smaller-dimensional components below.
The first alternative also treats conjugate intersections, projections
contained in a proper closed set, and the diagonal. -/
structure Strata (J : Type*) (pairs : Datum → Prop) (proper : Set S → Prop)
    (height : S → ℝ) (δ : S → S → ℝ) where
  closed : Deletions proper
  dim : J → ℕ
  locus : J → S → S → Prop
  top : J
  full : ∀ p q, locus top p q
  classify : ∀ i : J,
    (∃ E : Set S, proper E ∧ ∃ u : Finset J, (∀ j ∈ u, dim j < dim i) ∧
      ∀ p q, locus i p q → p ≠ q → p ∉ E → q ∉ E → ∃ j ∈ u, locus j p q) ∨
    (∃ R : Resolution pairs height δ, ∀ A ∈ R.Y.generic,
      ∃ u : Finset J, (∀ j ∈ u, dim j < dim i) ∧ ∀ p q, locus i p q → p ≠ q →
        (∃ y ∈ A, R.left y = p ∧ R.right y = q) ∨ ∃ j ∈ u, locus j p q)

variable (Z : Strata J pairs proper height δ)

theorem Strata.separation (hv : Truncated pairs) (hh : ∀ p, 0 ≤ height p)
    {ρ : ℝ} (hr : 0 < ρ) (i : J) : Separated proper height δ ρ (Z.locus i) := by
  suffices h : ∀ n, ∀ k, Z.dim k = n → Separated proper height δ ρ (Z.locus k) from
    h _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    have smaller (u : Finset J) (hu : ∀ j ∈ u, Z.dim j < Z.dim k) :
        Separated proper height δ ρ (fun p q ↦ ∃ j ∈ u, Z.locus j p q) :=
      Separated.family Z.closed fun j hj ↦ ih _ ((hu j hj).trans_eq hk) j rfl
    rcases Z.classify k with ⟨E, he, u, hu, h⟩ | ⟨R, h⟩
    · obtain ⟨F, hf, C, hc⟩ := smaller u hu
      refine ⟨E ∪ F, Z.closed.union he hf, C, ?_⟩
      intro p q hv hn hp hq
      exact hc p q (h p q hv hn (fun h ↦ hp (.inl h)) (fun h ↦ hq (.inl h))) hn
        (fun h ↦ hp (.inr h)) (fun h ↦ hq (.inr h))
    · obtain ⟨C, hc⟩ := R.generic_separation hv hh hr
      obtain ⟨u, hu, hcov⟩ := h _ hc
      obtain ⟨E, he, D, hd⟩ := smaller u hu
      refine ⟨E, he, max C D, ?_⟩
      intro p q hv hn hp hq
      rcases hcov p q hv hn with ⟨y, hy, rfl, rfl⟩ | hbad
      · exact le_trans hy (add_le_add_right (le_max_left _ _) _)
      · exact (hd _ _ hbad hn hp hq).trans (add_le_add_right (le_max_right _ _) _)

end BeyondBox.TwistKummer
