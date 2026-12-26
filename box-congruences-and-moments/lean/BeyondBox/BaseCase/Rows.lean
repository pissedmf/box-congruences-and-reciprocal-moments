module

public import BeyondBox.BaseCase.Criterion

/-!
# Reading the square system as multivariate polynomials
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

open Specialization MvPolynomial Systems

open BoxMoments.Grid

def extend (c : Entries L.Γ → ZMod p) (j : L.Γ) : Coeff ι (ZMod p) :=
  fun e => if h : e ∈ L.Γ then c (j,⟨e,h⟩) else 0

def rows (c : Entries L.Γ → ZMod p) (j : L.Γ) := Grid.poly L.Γ (L.extend c j)

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem supported (c : Entries L.Γ → ZMod p) (j : L.Γ) :
    Supported L.Γ (L.rows c j) := by
  intro e he
  by_contra h
  simp [rows,Grid.array,coeff_poly,h] at he

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem evaluate {A : Type*} [CommRing A] (f : ZMod p →+* A) (x : ι → A)
    (c : Entries L.Γ → ZMod p) (j : L.Γ) :
    eval₂Hom f x (L.rows c j) = Cluster.value (f ∘ c) j x := by
  rw [rows,eval_poly,Grid.value,← sum_attach]
  change ∑ e : L.Γ, f (L.extend c j e.val) * _ = _
  simp [extend,Cluster.value,monomials]

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem roots (c : Entries L.Γ → ZMod p) (s : ι → ZMod p) (j : L.Γ) :
    eval s (L.rows c j) = Cluster.value c j s := by
  exact L.evaluate (RingHom.id _) s c j

omit [Fintype J] [∀ j, Fintype (W j)] in
theorem paths (c : Entries L.Γ → ZMod p) (s : ι → ZMod p) (j : L.Γ)
    (u : ι → Curves.Poly p) :
    eval₂Hom (Polynomial.C.comp (algebraMap (ZMod p) (Curves.Closure p))) u (L.rows c j) =
    Witness.eqn ((algebraMap (ZMod p) (Curves.Closure p)).comp (Cluster.params c s)) j u := by
  rw [L.evaluate]
  simp [Cluster.value,Witness.eqn,Witness.coeff,Cluster.params]

end Layout

end BeyondBox.BaseCase
