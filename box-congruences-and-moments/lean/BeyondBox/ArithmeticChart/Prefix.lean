module

public import BeyondBox.ArithmeticChart.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Projecting closed and open conditions onto a shorter tuple
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ α F : Type*} [Field F] {m M d k a r : ℕ}
  {x : σ → F} {u : Fin m → F} {z : F}
  {P T : Finset (Form (Fin (m+1)))} {H : OneVar (Fin m)}

def passes (x : σ → F) (T : Finset (Form σ)) := ∀ t ∈ T, evaluate x t ≠ 0

def coefficients (Q : OneVar σ) (j : ℕ) :=
  (Q.support.filter (fun i => j ≤ i)).image Q.coeff

theorem coefficient_cost {Q : OneVar σ} (h : Short M a Q) (j : ℕ) :
    ∀ f ∈ coefficients Q j, Cost M a f := by
  intro f hf
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  exact h i

theorem coefficient_vanish (Q : OneVar σ) (j : ℕ) :
    x ∈ locus (coefficients Q j) F ↔ ∀ i, j ≤ i → (fibre x Q).coeff i = 0 := by
  constructor
  · intro h i hi
    rw [fibre_coeff]
    by_cases he : i ∈ Q.support
    · exact h _ (mem_image_of_mem _ (mem_filter.mpr ⟨he,hi⟩))
    · rw [notMem_support_iff.mp he,map_zero]
  · intro h f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    rw [← fibre_coeff]
    exact h i (mem_filter.mp hi).2

def allCoeffs (A : Finset α) (Q : α → OneVar σ) :=
  A.biUnion fun i => coefficients (Q i) 0

theorem all_cost {A : Finset α} {Q : α → OneVar σ} (h : ∀ i ∈ A, Short M a (Q i)) :
    ∀ f ∈ allCoeffs A Q, Cost M a f := by
  intro f hf
  obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hf
  exact coefficient_cost (h i hi) 0 f hf

theorem all_vanish (A : Finset α) (Q : α → OneVar σ) :
    x ∈ locus (allCoeffs A Q) F ↔ ∀ i ∈ A, fibre x (Q i) = 0 := by
  constructor
  · intro h i hi
    have hh : x ∈ locus (coefficients (Q i) 0) F :=
      fun f hf => h _ (mem_biUnion.mpr ⟨i,hi,hf⟩)
    ext j
    exact ((coefficient_vanish _ _).mp hh j (Nat.zero_le j)).trans (coeff_zero _).symm
  · intro h f hf
    obtain ⟨i,hi,hf⟩ := mem_biUnion.mp hf
    have hh : x ∈ locus (coefficients (Q i) 0) F :=
      (coefficient_vanish _ _).mpr (by simp [h i hi])
    exact hh f hf

def closedPrefix (P : Finset (Form (Fin (m+1)))) (H : OneVar (Fin m)) (r d : ℕ) :=
  coefficients H (r+1) ∪ allCoeffs P (fun Q => reduceBy H (dropFirst Q) r d)

def prefixBudget (d : ℕ) :=
  max (growth d d d) (d+(growth d d d+1)*d)

theorem closed_cost (hs : ∀ Q ∈ P, Cost M d Q) (hH : Short M (growth d d d) H) :
    ∀ f ∈ closedPrefix P H r d, Cost M (prefixBudget d) f := by
  intro f hf
  rcases mem_union.mp hf with h|h
  · exact (coefficient_cost hH _ _ h).mono (le_max_left _ _)
  · have hh := all_cost (A := P) (Q := fun Q => reduceBy H (dropFirst Q) r d)
      (fun Q hQ => hH.reduce (hs Q hQ).dropped _ _)
    exact (hh f h).mono (le_max_right _ _)

theorem closed_vanish :
    u ∈ locus (closedPrefix P H r d) F ↔ (fibre u H).natDegree ≤ r ∧ Rest u P H r d := by
  rw [natDegree_le_iff_coeff_eq_zero,Rest,← all_vanish]
  have hh := coefficient_vanish (x := u) H (r+1)
  constructor
  · exact fun h => ⟨hh.mp fun f hf => h _ (mem_union_left _ hf),
      fun f hf => h _ (mem_union_right _ hf)⟩
  · rintro ⟨h,h'⟩ f hf
    exact (mem_union.mp hf).elim (hh.mpr h f) (h' f)

/-- Choose a single coefficient for each nonzero specialized polynomial.
This does not increase the number of open conditions. -/
theorem select_tests [Fintype α] (Q : α → OneVar σ)
    (h : ∀ i, Short M a (Q i)) (hv : ∀ i, fibre x (Q i) ≠ 0) :
    ∃ T : Finset (Form σ), T.card ≤ Fintype.card α ∧ (∀ t ∈ T, Cost M a t) ∧
      passes x T ∧ ∀ w : σ → AlgebraicClosure ℚ, passes w T → ∀ i, fibre w (Q i) ≠ 0 := by
  have hp (i : α) : ∃ j, evaluate x ((Q i).coeff j) ≠ 0 := by
    by_contra! he
    apply hv i
    ext j
    rw [fibre_coeff,he,coeff_zero]
  choose j hj using hp
  let f (i : α) := (Q i).coeff (j i)
  refine ⟨univ.image f,card_image_le.trans_eq (card_univ),?_,?_,?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact h i (j i)
  · intro g hg
    obtain ⟨i,_,rfl⟩ := mem_image.mp hg
    exact hj i
  · intro w hw i he
    apply hw _ (mem_image_of_mem _ (mem_univ i))
    unfold f
    rw [← fibre_coeff,he,coeff_zero]

end BeyondBox.ArithmeticChart
