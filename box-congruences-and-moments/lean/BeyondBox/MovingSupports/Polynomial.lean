module

public import BeyondBox.MovingSupports.Evaluation
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Ambient polynomial evaluation coordinates
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Module
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P : Type} {N : ℕ}

/-- Total-degree polynomial tests on the fixed affine chart. -/
def Degree (coords : P → Fin N → ℚ) (D : ℕ) (f : P → ℚ) : Prop :=
  ∃ q : MvPolynomial (Fin N) ℚ, q.totalDegree ≤ D ∧ ∀ x, f x = aeval (coords x) q

/-- Linear functionals on evaluation vectors recover the polynomials,
by finite-dimensional double duality. -/
theorem degree_coordinates (coords : P → Fin N → ℚ) (D : ℕ) :
    ∃ (H : ℕ) (v : P → Fin H → ℚ), Evaluations v (Degree coords D) := by
  let V := restrictTotalDegree (Fin N) ℚ D
  let E := Dual ℚ V
  let H := finrank ℚ E
  let e : E ≃ₗ[ℚ] (Fin H → ℚ) := (finBasis ℚ E).equivFun
  let ev (x : P) : E := (aeval (coords x)).toLinearMap.comp V.subtype
  let v (x) := e (ev x)
  refine ⟨H,v,?_,?_,?_⟩
  · intro x hx
    have he : ev x = 0 := e.map_eq_zero_iff.mp hx
    have ho : (1 : MvPolynomial (Fin N) ℚ) ∈ V :=
      (mem_restrictTotalDegree _ _ _).mpr (by simp)
    have h := LinearMap.congr_fun he ⟨1,ho⟩
    change aeval (coords x) (1 : MvPolynomial (Fin N) ℚ) = 0 at h
    exact one_ne_zero ((map_one _).symm.trans h)
  · rintro f ⟨q,hq,hf⟩
    let z : V := ⟨q,(mem_restrictTotalDegree _ _ _).mpr hq⟩
    refine ⟨(evalEquiv ℚ V z).comp e.symm.toLinearMap,fun x ↦ ?_⟩
    change f x = evalEquiv ℚ V z (e.symm (e (ev x)))
    rw [LinearEquiv.symm_apply_apply]
    exact hf x
  intro L
  let z := (evalEquiv ℚ V).symm (L.comp e.toLinearMap)
  refine ⟨z.val,(mem_restrictTotalDegree _ _ _).mp z.property,fun x ↦ ?_⟩
  exact (apply_evalEquiv_symm_apply ℚ V (ev x) (L.comp e.toLinearMap)).symm

theorem degree_restrictions (coords : P → Fin N → ℚ) (D : ℕ) (F : Set P)
    (h : F.Nonempty) :
    ∃ H, 0 < H ∧ Nonempty (Restrictions F (Degree coords D) H) := by
  obtain ⟨H,u,hu⟩ := degree_coordinates coords D
  obtain ⟨B⟩ := hu.restrict h
  rw [Fintype.card_fin] at B
  exact ⟨H,B.pos.trans_le B.le,⟨B⟩⟩

end BeyondBox.MovingSupports
