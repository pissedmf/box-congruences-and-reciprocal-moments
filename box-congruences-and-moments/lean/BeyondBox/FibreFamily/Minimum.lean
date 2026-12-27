module

public import BeyondBox.FibreFamily.Converse
public import BeyondBox.FibreFamily.RationalField
public import BeyondBox.FibreFamily.Completed
public import Mathlib.Algebra.Polynomial.Lifts

/-!
# From an ordinary minimum formula to the finite derivation model
-/

@[expose] public section

noncomputable section

open Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K L : Type} [Field K] [Field L] {D : Scale K} {A : Subfield K} {z : K}

theorem free_of_minimum (hz : D.high z 0)
    (h : ∀ p : Polynomial A, ∀ t : ℝ, D.high (aeval z p) t ↔ ∀ i, D.high (p.coeff i) t) :
    Transcendental (ground D A) (D.red (D.inside hz)) := by
  apply (gauss_iff (A := A) hz).mpr
  intro p hp t
  have hl : p ∈ lifts A.subtype :=
    (lifts_iff_coeff_lifts _).mpr (fun i => ⟨⟨_,hp i⟩,rfl⟩)
  obtain ⟨q,rfl⟩ := (mem_lifts _).mp hl
  have he := h q t
  rw [aeval_def,eval₂_eq_eval_map] at he
  simp only [coeff_map]
  exact he

def Completed.gauss (H : Completed D A L)
    (hf : letI := (aeval z : Polynomial A →ₐ[A] K).toRingHom.toAlgebra
          IsFractionRing (Polynomial A) K)
    (h : ∀ p : Polynomial A, ∀ t : ℝ, D.high (aeval z p) t ↔ ∀ i, D.high (p.coeff i) t) :
    GaussField D A z := by
  have hz : D.high z 0 := by
    rw [← aeval_X (R := A) z]
    apply (h X _).mpr
    intro i
    rw [coeff_X]
    split
    · exact D.one
    exact D.zero _
  exact ⟨H.expansion,hz,free_of_minimum hz h,hf⟩

end BeyondBox.FibreFamily
