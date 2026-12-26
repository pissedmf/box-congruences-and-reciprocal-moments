module

public import BeyondBox.Specialization.Reduction
public import BeyondBox.Sparse.ScalarSets

/-!
# Reducing equations and open tests

A closed path locus is supplied by its equations in the parameters
and measured point. On the complementary open one of the tests is
a unit. The chart also records the original equations at the point.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.Specialization

variable {ι : Type*} {K : ι → Type*} {A B : Type*} [CommRing A] [CommRing B]

structure Chart (K : ι → Type*) where
  Param : Type
  eqs : Finset (MvPolynomial (Param ⊕ Sigma K) ℤ)
  tests : ℕ → Finset (MvPolynomial (Param ⊕ Sigma K) ℤ)

namespace Chart

variable (G : Chart K)

abbrev Out (K : ι → Type*) (A : Type*) := ∀ i, K i → A

def atPoint (c : G.Param → A) (z : Out K A) :=
  eval₂Hom (Int.castRingHom A) (Sum.elim c (fun j : Sigma K => z j.1 j.2))

def Pass (c : G.Param → A) (k : ℕ) (z : Out K A) : Prop :=
  (∀ f ∈ G.eqs, G.atPoint c z f = 0) ∧ ∃ f ∈ G.tests k, IsUnit (G.atPoint c z f)

def family : Family K :=
  fun p _ R => ∃ c : G.Param → ZMod p, R = G.Pass c

def post (h : A →+* B) (z : Out K A) : Out K B := fun i j => h (z i j)

theorem at_map (h : A →+* B) (c : G.Param → A) (z : Out K A)
    (f : MvPolynomial (G.Param ⊕ Sigma K) ℤ) :
    G.atPoint (h ∘ c) (post h z) f = h (G.atPoint c z f) := by
  have hi : h.comp (Int.castRingHom A) = Int.castRingHom B := by ext; simp
  change eval₂ _ _ _ = h (eval₂ _ _ _)
  rw [hom_eval₂,hi]
  congr 1
  funext i
  cases i <;> rfl

theorem pass_map {c : G.Param → A} {k : ℕ} {z : Out K A}
    (h : A →+* B) (hP : G.Pass c k z) :
    G.Pass (h ∘ c) k (post h z) := by
  obtain ⟨he,f,hf,hu⟩ := hP
  constructor
  · intro g hg
    rw [at_map,he g hg,map_zero]
  · exact ⟨f,hf,by rw [at_map]; exact hu.map h⟩

end Chart

end BeyondBox.Specialization
