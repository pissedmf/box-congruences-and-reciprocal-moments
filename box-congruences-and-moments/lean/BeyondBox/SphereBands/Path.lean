module

public import BeyondBox.SphereBands.Surface
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Fin.VecNotation

/-!
# Why polynomial paths do not fill the residual surface
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands


/-- A surface projecting onto a pair of coordinates cannot have a
Zariski-dense polynomial path. -/
theorem path_obstruction {d : ℕ} (S : Set (Fin d → ℂ)) (idx : Fin 2 → Fin d)
    (h : ∀ y, ∃ z ∈ S, z ∘ idx = y) (p : Fin d → Polynomial ℂ) :
    ∃ G : MvPolynomial (Fin d) ℂ, aeval p G = 0 ∧ ∃ z ∈ S, eval z G ≠ 0 := by
  have hi : ¬AlgebraicIndependent ℂ (p ∘ idx) := by
    intro he
    have hc := he.cardinalMk_le_trdeg
    rw [Polynomial.trdeg_of_isDomain, Cardinal.mk_fin] at hc
    norm_num at hc
  rw [algebraicIndependent_iff] at hi
  push Not at hi
  obtain ⟨F, hf, hn⟩ := hi
  have hv : ∃ y, eval y F ≠ 0 := by
    by_contra! he
    exact hn (MvPolynomial.funext fun y => (he y).trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := hv
  obtain ⟨z, hz, he⟩ := h y
  refine ⟨rename idx F, ?_, z, hz, ?_⟩
  · rw [aeval_rename]
    exact hf
  rwa [eval_rename, he]

def coordinateSection (u : ℂ) : Set (Fin 4 → ℂ) :=
  {x | x ∈ level u ∧ x 0 = 0}

/-- The residual two-sphere is such a surface over the algebraic closure. -/
theorem section_path_obstruction (u : ℂ) (p : Fin 4 → Polynomial ℂ) :
    ∃ G : MvPolynomial (Fin 4) ℂ, aeval p G = 0 ∧
      ∃ z ∈ coordinateSection u, eval z G ≠ 0 := by
  apply path_obstruction _ (fun i => i.succ.succ)
  intro y
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u - ∑ i, y i^2) (show 0 < 2 by decide)
  refine ⟨Fin.cons 0 (Fin.cons r y), ⟨?_, by simp⟩, ?_⟩
  · change ∑ i : Fin 4, (Fin.cons (0:ℂ) (Fin.cons r y) i)^2 = u
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
    rw [Fin.sum_univ_succ]
    simp [hr]
  funext i
  simp

/-- Nonconstant paths do occur on that section, through a real point
when r is real. Thus a whole-surface exclusion of paths is impossible. -/
theorem section_has_path (r : ℂ) :
    ∃ p : Fin 4 → Polynomial ℂ, p 2 = Polynomial.X ∧
      ∀ z : ℂ, (fun i => Polynomial.eval z (p i)) ∈ coordinateSection (r^2) := by
  let p : Fin 4 → Polynomial ℂ :=
    ![0, Polynomial.C r, Polynomial.X, Polynomial.C Complex.I * Polynomial.X]
  refine ⟨p, rfl, ?_⟩
  intro z
  constructor
  · change ∑ i, (Polynomial.eval z (p i))^2 = r^2
    simp [p, Fin.sum_univ_succ, mul_pow, Complex.I_sq]
  simp [p]

end BeyondBox.SphereBands
