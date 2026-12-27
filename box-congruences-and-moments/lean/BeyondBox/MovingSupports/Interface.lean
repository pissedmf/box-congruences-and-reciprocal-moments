module

public import BeyondBox.MovingSupports.Selection
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interfaces for the transverse hyperplane selection
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P : Type}

/-- Auxiliary equation coefficients. The entry at zero is the constant. -/
abbrev Coeff (N p : ℕ) := Fin (N+1) → ZMod p

def cutTrace (A : Finset P) (V : Set P) := A.filter (· ∈ V)

/-- Uniform escape from nontrivial polynomial cuts. -/
def PolynomialEscape (A : ℕ → Finset P) (fibre : ℕ → Set P)
    (degree : ℕ → (P → ℚ) → Prop) : Prop :=
  ∀ D : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ f : P → ℚ, degree D f → (∃ x ∈ fibre i, f x ≠ 0) →
      ((cutTrace (A i) {x | f x = 0}).card : ℝ) < ε * (A i).card

theorem SupportSystem.Escapes.polynomial {Y : Type} {S : SupportSystem P Y}
    {A : ℕ → Finset P} {y : ℕ → Y} (h : S.Escapes A y)
    {degree : ℕ → (P → ℚ) → Prop}
    (hcut : ∀ D, ∃ B, ∀ f, degree D f → S.cut B {x | f x = 0}) :
    PolynomialEscape A (S.points ∘ y) degree := by
  intro D ε hε
  obtain ⟨B,hB⟩ := hcut D
  filter_upwards [h B ε hε] with i hi f hf hn
  obtain ⟨x,hx,hx'⟩ := hn
  exact hi _ (hB f hf) (fun e ↦ hx' (e hx))

/-- Output of the auxiliary-prime lemma, simultaneously for every fixed
interpolation degree and lower bound for the prime. All constants and
the family have already been fixed when these quantifiers are reached. -/
def TransverseSelection (N : ℕ) (X : ℕ → ℝ) (a b : ℝ)
    (A : ℕ → Finset P) (fibre : ℕ → Set P)
    (degree : ℕ → (P → ℚ) → Prop)
    (transverse : ℕ → (p : ℕ) → Coeff N p → P → Prop) : Prop :=
  ∀ D Nmin : ℕ, ∀ᶠ i in atTop, ∃ p : ℕ, p.Prime ∧ Nmin ≤ p ∧
    X i ^ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ X i ^ b ∧
    ∃ w : Coeff N p, w ≠ 0 ∧ ∃ T : Finset P, T ⊆ A i ∧
      (∀ x ∈ T, transverse i p w x) ∧
      (∀ f : P → ℚ, degree D f → (∀ x ∈ T, f x = 0) → ∀ x ∈ fibre i, f x = 0)

end BeyondBox.MovingSupports
