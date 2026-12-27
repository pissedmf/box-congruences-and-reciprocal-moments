module

public import BeyondBox.SphereBands.Specialize

/-!
# Cartesian evaluation on an arbitrary complex locus
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

variable {t d D : ℕ} {A : Finset (Fin d → ℤ)} {S : Set (Fin d → ℂ)}

/-- The restriction kernel on one factor. -/
def HasEquation (A : Finset (Fin d → ℤ)) (S : Set (Fin d → ℂ)) (D : ℕ) : Prop :=
  ∃ G : MvPolynomial (Fin d) ℚ, G.totalDegree ≤ D ∧
    (∃ x ∈ S, aeval x G ≠ 0) ∧ ∀ x ∈ A, aeval (fun i => (x i : ℚ)) G = 0

private theorem detect (h : ¬HasEquation A S D)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.totalDegree ≤ D) {s : Fin d → ℂ}
    (hs : s ∈ S) (hne : eval s P ≠ 0) :
    ∃ x ∈ A, eval (fun i => (x i : ℂ)) P ≠ 0 := by
  obtain ⟨f, hf⟩ := project_ne hne
  by_contra! hvan
  apply h
  refine ⟨project P f, (degree_project P f).trans hP, ⟨s, hs, hf⟩, fun x hx => ?_⟩
  rw [eval_project]
  simpa using congrArg f (hvan x hx)

private theorem site_section (P : MvPolynomial (Fin t × Fin d) ℂ)
    (x : Fin t → Fin d → ℂ) (j : Fin t) :
    ∃ f : MvPolynomial (Fin d) ℂ, f.totalDegree ≤ P.totalDegree ∧
      ∀ z, eval z f = eval (Function.uncurry (Function.update x j z)) P := by
  let g : Fin t × Fin d → MvPolynomial (Fin d) ℂ :=
    fun p => if p.1 = j then X p.2 else C (x p.1 p.2)
  refine ⟨eval₂Hom C g P, degree_section P g (fun p => ?_), fun z => ?_⟩
  · unfold g
    split <;> simp
  rw [eval_section]
  congr 2
  funext p
  by_cases h : p.1 = j <;> simp [g, Function.uncurry, h]

/-- A complex section nonzero somewhere on the Cartesian power, and zero at
every tuple of sites, supplies a rational equation in a single factor.
Previously fixed sites need not belong to the complex locus. -/
theorem complex_tensor_kernel {P : MvPolynomial (Fin t × Fin d) ℂ}
    (hP : P.totalDegree ≤ D)
    (hnon : ∃ X : Fin t → Fin d → ℂ, (∀ i, X i ∈ S) ∧ eval (Function.uncurry X) P ≠ 0)
    (hvan : ∀ X : Fin t → Fin d → ℤ, (∀ i, X i ∈ A) →
      eval (fun p => (X p.1 p.2 : ℂ)) P = 0) : HasEquation A S D := by
  by_contra h
  obtain ⟨X, hX, hn⟩ := hnon
  have step (s : Finset (Fin t)) :
      ∃ y : Fin t → Fin d → ℂ, eval (Function.uncurry y) P ≠ 0 ∧
        (∀ i ∉ s, y i ∈ S) ∧ (∀ i ∈ s, ∃ x ∈ A, (fun l => (x l : ℂ)) = y i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨X, hn, fun i _ => hX i, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨y, hy, hS, hA⟩ := ih
      obtain ⟨f, hd, hf⟩ := site_section P y j
      obtain ⟨z, hz, he⟩ := detect h (hd.trans hP) (hS j hj)
        (by rw [hf, Function.update_eq_self]; exact hy)
      rw [hf] at he
      refine ⟨_, he, ?_, ?_⟩
      · intro i hi
        rw [mem_insert, not_or] at hi
        rw [Function.update_of_ne hi.1]
        exact hS i hi.2
      intro i hi
      by_cases e : i = j
      · subst i
        exact ⟨z, hz, by rw [Function.update_self]⟩
      rw [Function.update_of_ne e]
      exact hA i ((mem_insert.mp hi).resolve_left e)
  obtain ⟨y, hy, _, hA⟩ := step univ
  choose z hz he using fun i => hA i (mem_univ _)
  apply hy
  have heq : y = fun i l => (z i l : ℂ) := (funext he).symm
  rw [heq]
  exact hvan z hz

theorem degree_complex {ι : Type*} (P : MvPolynomial ι ℚ) :
    (MvPolynomial.map (algebraMap ℚ ℂ) P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_le
  intro m hm
  exact le_totalDegree (support_map_subset (algebraMap ℚ ℂ) P hm)

theorem tensor_kernel {P : MvPolynomial (Fin t × Fin d) ℚ}
    (hP : P.totalDegree ≤ D)
    (hnon : ∃ X : Fin t → Fin d → ℂ, (∀ i, X i ∈ S) ∧ aeval (Function.uncurry X) P ≠ 0)
    (hvan : ∀ X : Fin t → Fin d → ℤ, (∀ i, X i ∈ A) →
      aeval (fun p => (X p.1 p.2 : ℚ)) P = 0) :
    ∃ G : MvPolynomial (Fin d) ℚ, G.totalDegree ≤ D ∧
      (∃ x ∈ S, aeval x G ≠ 0) ∧ ∀ x ∈ A, aeval (fun i => (x i : ℚ)) G = 0 := by
  apply complex_tensor_kernel (P := MvPolynomial.map (algebraMap ℚ ℂ) P)
  · apply le_trans _ hP
    exact degree_complex P
  · simpa only [eval_complex] using hnon
  intro X hX
  rw [eval_complex]
  have hcast := cast_eval P (fun p => (X p.1 p.2 : ℚ))
  rw [hvan X hX] at hcast
  simpa using hcast.symm

end BeyondBox.SphereBands
