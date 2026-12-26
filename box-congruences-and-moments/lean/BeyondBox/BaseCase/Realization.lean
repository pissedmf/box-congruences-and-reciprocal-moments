module

public import BeyondBox.BaseCase.Valid

/-!
# The geometric realization required for one fixed support

The support enters through its prime ideal and defining equations. No
cardinality of a set of solutions occurs here. The height cost C for
the base must be uniform in the number of copies.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BeyondBox.Sparse BeyondBox.Height
open scoped Classical

namespace BeyondBox.BaseCase

variable {J ι : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (J → ℕ)} {θ : J → ℝ} {F : Family W} {K N d r : ℕ} {α δ σ C : ℝ}
  {p : ℕ} [Fact p.Prime]

namespace Layout

variable (L : Layout ι W Λ)

open Asymptotic Geometry Support

abbrev Vector (D : J → Type*) := (Σ j, D j) → ℤ

abbrev unflatten (D : J → Type*) : Vector D ≃ Digits D :=
  Equiv.piCurry (fun j (_ : D j) => ℤ)

def empty (I A : Type*) : Tests I A Empty where
  b := Empty.elim
  unit l := Empty.elim l

def rank (D W : J → Type*) [∀ j, Fintype (D j)] [∀ j, Fintype (W j)] (j : J) :=
  Fintype.card (D j) + Fintype.card (W j)

variable {X : Inputs D W} {pairs : Datum → Prop}

abbrev Data (pairs : Datum → Prop) (X : Inputs D W) (θ : J → ℝ)
    (K N r : ℕ) (δ σ C : ℝ) :=
  GeometryData pairs X (L.Slots D) L.Γ L.b θ K N r (rank D W) δ σ C

/-- A principal open on the model pulls back to a tuple open. The
arithmetic point can depend on the auxiliary prime and the chosen lifts.
A single lift must satisfy every condition defining that open. -/
def Realizes (V : Fibre X.S (Σ j, D j)) (G : L.Data pairs X θ K N r δ σ C) :=
  ∀ O : G.Ω → Prop, (∀ᶠ z in G.generic, O z) →
    ∃ A : Opens V (Fin r) (L.Slots D), ∀ᶠ i in U,
      ∀ p x q, Geometry.Admissible A (empty _ _) i p x q →
        (X.S.N i:ℝ)^σ < p →
        (∀ j, (q j).natAbs ≤ X.S.N i ^ 2) →
        (∃ c, ∀ j, (q j : ZMod (X.S.N i)) = L.record (X.a i) (X.start i) c j) →
        (∀ j, unflatten D (x j) ∈ productGrid (X.g i)) →
        (∀ j, L.Valid K (X.S.N i) q (unflatten D (x j))) →
        ∃ z, G.idx z = i ∧ O z

def Models (pairs : Datum → Prop) (D : J → Type*) [∀ j, Fintype (D j)]
    [∀ j, DecidableEq (D j)] (θ : J → ℝ) (K N : ℕ) (δ σ : ℝ) :=
  ∀ (X : Inputs D W) (V : Fibre X.S (Σ j, D j)), ∃ C : ℝ,
    ∀ r : ℕ, 3 ≤ r → ∃ G : L.Data pairs X θ K N r δ σ C, L.Realizes V G

end Layout

end BeyondBox.BaseCase
