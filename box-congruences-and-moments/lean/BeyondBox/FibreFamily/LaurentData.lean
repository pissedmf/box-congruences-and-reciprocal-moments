module

public import BeyondBox.FibreFamily.LaurentOrder
public import BeyondBox.FibreFamily.FormalTests

/-!
# The original Laurent formulation of the local table
-/

@[expose] public section

noncomputable section

open Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k : Type} [Field K] [Field k] {D : Scale K} {A : Subfield K}
  {r : K} {m b d : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

namespace Laurent

/-- A Laurent equation and a base pair with poles of order at most b,
represented by their common numerators after multiplication by t^b. -/
structure Data (R : Root D A r m) (γ : Fin 2 → ℝ) (d b : ℕ) (k : Type) [Field k] where
  l : ℕ
  freeze : d*b < l
  short : l ≤ m
  embed : k →+* K
  constant : ∀ a, Constant D A (embed a)
  polynomial : Plane (PowerSeries k)
  total : polynomial.totalDegree ≤ d
  point : Fin 2 → PowerSeries k
  motion : ∀ j, Motion R (γ j)
  starts : ∀ j, X^l ∣ (motion j).table

namespace Data

variable (T : Data R γ d b k)

def G := equation T.embed b T.polynomial

def base (j : Fin 2) := PowerSeries.map T.embed (T.point j)

def original := divided b T.base

def displacement (j : Fin 2) := includeSeries K ((T.motion j).initial : PowerSeries K)

def gradient : Prop := ∃ j, ¬ order (MvPolynomial.eval T.original (MvPolynomial.pderiv j T.G)) (b+1)

def contact : Prop := order (MvPolynomial.eval (T.original + T.displacement) T.G) m

theorem moved :
    divided b (fun i => T.base i + PowerSeries.X^b * ((T.motion i).initial : PowerSeries K)) =
      T.original + T.displacement := by
  funext i
  rw [divided,map_add,map_mul,map_pow,mul_add,
    show includeSeries K PowerSeries.X = t K from rfl,inv_mul_cancel_left₀ (pow_ne_zero _ (t_ne_zero (K := K)))]
  rfl

def formal (hg : T.gradient) (hc : T.contact) : Formal R γ d b k where
  l := T.l
  freeze := T.freeze
  short := T.short
  embed := T.embed
  constant := T.constant
  equation := clear d b T.polynomial
  total := (degree _).trans T.total
  pole e := by rw [coeff]; exact dvd_mul_left _ _
  base := T.point
  motion := T.motion
  starts := T.starts
  witness := by
    obtain ⟨j,hj⟩ := hg
    exact ⟨j,fun h => hj ((gradient_iff T.embed T.total T.base j).mp h)⟩
  order := by
    apply (contact_iff _ T.total _).mpr
    rw [show (fun i => PowerSeries.map T.embed (T.point i) +
        PowerSeries.X^b * ((T.motion i).initial : PowerSeries K)) =
      (fun i => T.base i + PowerSeries.X^b * ((T.motion i).initial : PowerSeries K)) from rfl,
      T.moved]
    exact hc

def input : Fin 2 ⊕ Exponent → LaurentSeries K := Sum.elim T.original T.G.coeff

def passes (P : Test) : Prop :=
  ¬ order (MvPolynomial.eval₂Hom (Int.castRingHom (LaurentSeries K)) T.input P) (b+1)

end Data

end Laurent

end BeyondBox.FibreFamily
