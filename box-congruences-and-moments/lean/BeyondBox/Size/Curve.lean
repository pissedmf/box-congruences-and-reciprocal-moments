module

public import BeyondBox.Size.Rank

/-!
# A controlled polynomial curve from finite contact data
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

open Jet

local instance : Module ℤ U.Limit := AddCommGroup.toIntModule _

local instance (i : ι) : Module ℤ (U.F i) := AddCommGroup.toIntModule _

namespace Local

variable {T : Table V} (L : Local T)

open Eliminant

variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
  (φ : U.Limit →+* E)

/-- The path is obtained for the curve of relations. The original equation
only enters through the finite contact conditions. -/
theorem curve {C : ℕ} (hg : U.Growing) (hc : T.Many C) (hr : Family.Projection E) :
    ∃ (P : MvPolynomial (Fin 2) U.Limit) (p : Fin 2 → E[X]),
      P ≠ 0 ∧ relations L.direction (2*(4*C+3)) P ∧ (∀ e, V.Ratio (P.coeff e)) ∧
      0 < (p 0).natDegree ∧ (∀ i, (p i).eval 0 = φ (L.direction.XY i)) ∧
      MvPolynomial.aeval p (P.map φ) = 0 :=
  T.controlled_curve L.direction φ hg L.realizes hc (L.jets _ L.belongs L.first)
    (L.jets _ L.belongs L.second) hr

theorem all {C : ℕ} (hg : U.Growing) (hc : T.Many C) (hr : Family.Projection E)
    (d : ℕ) : solution φ L.direction d :=
  T.parametrizes L.direction φ hg L.realizes hc hr d

end Local

end BeyondBox.Size
