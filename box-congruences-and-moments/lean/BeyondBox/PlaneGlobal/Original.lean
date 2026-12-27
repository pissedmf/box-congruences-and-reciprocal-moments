module

public import BeyondBox.PlaneDeformation.Frozen
public import BeyondBox.FibreFamily.Application

/-!
# Laurent data and full contact on a frozen deformation
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.PlaneDeformation
open scoped Classical

namespace BeyondBox.PlaneGlobal

open FibreFamily.Laurent CurveValuation.Geometric

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ ζ : ℝ} {d E L : ℕ}

/-- The coefficients of the equation and the coordinates are given by
their numerators over the same denominator t^b. -/
structure LocalData (k : Type) [Field k] (d E b : ℕ) where
  polynomial : MvPolynomial (Fin 2) (PowerSeries k)
  total : polynomial.totalDegree ≤ d
  base : Fin 2 → PowerSeries k
  gradient : ∃ j, ¬ order (MvPolynomial.eval (divided b base)
    (MvPolynomial.pderiv j (equation (RingHom.id k) b polynomial))) (b+1)
  tests : ∀ κ : Fin 2 → ℕ, 0 < κ 0+κ 1 → (∀ j, κ j ≤ E) →
    ∃ q ∈ flags d κ, ¬ order (MvPolynomial.eval₂Hom (Int.castRingHom (LaurentSeries k))
      (Sum.elim (divided b base) (equation (RingHom.id k) b polynomial).coeff)
      (flag q)) (b+1)

def LocalData.meets {b : ℕ} (G : LocalData k d E b) (m : ℕ) (y : Fin 2 → PowerSeries k) :=
  order (MvPolynomial.eval (divided b G.base + (includeSeries k ∘ y))
    (equation (RingHom.id k) b G.polynomial)) m

/-- Every source point has the given initial displacement coefficients.
The remaining tail is arbitrary. Each contact label includes the copy index. -/
structure Original (T : Frozen k (Fin 2) γ δ) (d E L : ℕ) (ζ : ℝ) where
  length : ∀ c, E ≤ T.m c
  ratio : ∀ c, L * T.b c < T.m c
  frozen : ∀ c, d * T.b c < T.l c
  positive : ∀ c, ζ * T.m c ≤ T.l c
  data : ∀ c, LocalData k d E (T.b c)
  contact : ∀ z ∈ T.A.locus, ∀ c, ∃ y : Fin 2 → PowerSeries k,
    (data c).meets (T.m c) y ∧ ∀ j a, a ≤ 2*T.m c →
      PowerSeries.coeff a (y j) =
        if T.l c ≤ a then T.table c j a (MvPolynomial.eval z ∘ T.digits j) else 0

end BeyondBox.PlaneGlobal
