module

public import BeyondBox.FibreFamily.Change

/-!
# From the pre-substitution coefficient table to the contact model
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

/-- The local table before the change of variable. All powers of the
original variable here are nonnegative, since the given Laurent poles
have been cleared. -/
structure Raw (R : Root D A r m) (γ : Fin 2 → ℝ) (d b : ℕ) where
  l : ℕ
  freeze : d*b < l
  equation : Plane (fixed r)
  total : equation.totalDegree ≤ d
  fixed_equation : ∀ e, Original D A (equation.coeff e : K[X])
  pole : ∀ e, X^((d-(e 0+e 1))*b) ∣ (equation.coeff e : K[X])
  upper : ∀ e, (equation.coeff e : K[X]).natDegree ≤ (d+1)*b+2*m
  base : Fin 2 → K[X]
  fixed_base : ∀ j, Original D A (base j)
  degree : ∀ j, (base j).natDegree ≤ b+2*m
  motion : ∀ j, Motion R (γ j)
  starts : ∀ j, X^l ∣ (motion j).table
  raw : Fin 2 → K[X]
  recover : ∀ j i,
    (motion j).table.coeff i = r^min (i*R.den) (motion j).cap * (raw j).coeff i
  witness : ∃ j, ¬ X^((d+1)*b+1) ∣ MvPolynomial.eval₂Hom (fixed r).subtype
    base (MvPolynomial.pderiv j equation)
  order : X^(m+(d+1)*b) ∣ MvPolynomial.eval₂Hom (fixed r).subtype
    (fun j => base j + X^b * raw j) equation

namespace Raw

variable (T : Raw R γ d b)

theorem moved (j : Fin 2) :
    C (R.parameter^b) * (R.scaled b (T.base j) + X^b * (T.motion j).move) =
      dilate R.parameter (T.base j + X^b * T.raw j) := by
  rw [mul_add,R.recovery,map_add,map_mul,map_pow (dilate R.parameter),
    dilate_X,mul_pow,← map_pow,
    (T.motion j).substitution _ (T.recover j),mul_assoc]

def contact : Contact R γ d b where
  l := T.l
  freeze := T.freeze
  equation := R.transform d b T.equation
  base j := ⟨_,fixed_scaled R b (T.fixed_base j).fixed_mem⟩
  degree j := (R.degree _ _).trans (T.degree j)
  ground j := (T.fixed_base j).ground R b
  lower j i := D.lower ((T.fixed_base j).high R b i) (le_of_eq (by ring))
  motion := T.motion
  starts := T.starts
  witness := by
    obtain ⟨j,hj⟩ := T.witness
    exact ⟨j,fun h => hj ((R.gradient_order (d := d) T.equation j
      (fun i => R.recovery (b := b) (T.base i))).mp h)⟩
  order := (R.transform_order T.equation T.moved).mpr T.order

theorem control : Control T.contact :=
  ⟨(weighted.degree _ _ _ _).trans T.total,
    fun e => R.coefficient_band T.equation e (T.fixed_equation e) (T.pole e) (T.upper e)⟩

end Raw

end BeyondBox.FibreFamily
