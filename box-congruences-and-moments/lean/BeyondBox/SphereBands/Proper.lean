module

public import BeyondBox.SphereBands.Deform

/-!
# Properness at every nonzero level by simultaneous projective scaling
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k M t : ℕ}


/-- A form on the product with one projective scaling for all the sites.
Only homogeneity in that single block is used after taking its restriction. -/
structure ProductForm (d k M t : ℕ) where
  P : MvPolynomial (Variables d k M t) ℚ
  dimension : 3 ≤ d
  weight : ℕ
  homogeneous : ∀ (x : Fin t → Fin d → ℂ) (w : Fin k × Fin M → ℂ) (c : ℂ),
    aeval (join (Function.uncurry (fun i j => c * x i j)) w) P =
      c ^ weight * aeval (join (Function.uncurry x) w) P
  proper : ∃ (u : ℂ) (x : Fin t → Fin d → ℂ) (w : Fin k × Fin M → ℂ),
    (∀ i, x i ∈ level u) ∧ aeval (join (Function.uncurry x) w) P ≠ 0

namespace ProductForm

variable (F : ProductForm d k M t)

def value (X : Fin t → Fin d → ℤ) (w : Parameters k M) : ℂ :=
  aeval (join (fun p => (X p.1 p.2 : ℂ)) (fun p => (w p : ℂ))) F.P

/-- Every nonzero level receives a witness, with no rationality requirement
on the point witnessing properness. -/
theorem at_level {u : ℂ} (hu : u ≠ 0) :
    ∃ (x : Fin t → Fin d → ℂ) (w : Fin k × Fin M → ℂ),
      (∀ i, x i ∈ level u) ∧ aeval (join (Function.uncurry x) w) F.P ≠ 0 := by
  obtain ⟨_, x₀, w, hx₀, hn₀⟩ := F.proper
  obtain ⟨v, x, hv, hx, hn⟩ := nonzero_level F.dimension hx₀ hn₀
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (u/v) (show 0 < 2 by decide)
  have hc' : c ≠ 0 := by
    intro h
    apply div_ne_zero hu hv
    rw [← hc, h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨fun i j => c * x i j, w, ?_, ?_⟩
  · intro i
    change ∑ j, (c * x i j)^2 = u
    simp only [mul_pow, ← mul_sum, hc]
    rw [show (∑ j, x i j ^ 2) = v from hx i, div_mul_cancel₀ _ hv]
  rw [F.homogeneous]
  exact mul_ne_zero (pow_ne_zero _ hc') hn

theorem equation {u : ℂ} (hu : u ≠ 0) {A : Finset (Fin d → ℤ)} {b : Parameters k M}
    (h : ∀ X : Fin t → Fin d → ℤ, (∀ i, X i ∈ A) →
      ∀ w, OnGrid b F.P.totalDegree w → F.value X w = 0) :
    HasEquation A (level u) F.P.totalDegree := by
  obtain ⟨x, w, hx, hn⟩ := F.at_level hu
  exact grid_kernel le_rfl hx hn h

end ProductForm

/-- The height comparison on a principal open independent of the radius. -/
def HeightComparison (m : Measurement d M) (T : Set (Normals k M)) : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∃ (F : ProductForm d k M t) (C : ℝ),
    ∀ (R L U Δ : ℝ) (X : Fin t → Fin d → ℤ) (w : Parameters k M),
      1 ≤ R → 0 < Δ → Common R X → Admissible T w L U →
      Agreement m R X w L Δ → F.value X w ≠ 0 →
      ((k : ℝ) * ((t : ℝ) - 1) - 1) * (-Real.log Δ) ≤
        ((k : ℝ) * t + 3) * Real.log R + ((M : ℝ)+1) * k * Real.log U + C

end BeyondBox.SphereBands
