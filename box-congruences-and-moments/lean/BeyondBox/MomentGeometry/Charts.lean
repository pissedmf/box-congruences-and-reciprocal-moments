module

public import BeyondBox.Jacobian.Hypersurface

/-!
# A logarithmic form in resolution coordinates
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {L : Type} [Field L]

/-- The numerator of the logarithmic derivative of u/v, over u v. -/
def logNum (δ : Derivation ℤ L[X] L[X]) (u v : L[X]) := v * δ u - u * δ v

def ordinary (δ : ι → Derivation ℤ L[X] L[X]) (f : ι → L[X]) : Matrix ι ι L[X] :=
  Matrix.of fun i j => δ j (f i)

def logarithmic (δ : ι → Derivation ℤ L[X] L[X]) (u v : ι → L[X]) :
    Matrix ι ι L[X] :=
  Matrix.of fun i j => logNum (δ j) (u i) (v i)

/-- A local expression at the centre over infinity of an arbitrary polynomial
arc. The form dx₁ ∧ ⋯ ∧ dxₖ / H is a regular multiple A/B of a wedge
of logarithmic differentials dlog(uᵢ/vᵢ). We clear all denominators. -/
def LogChart (f : ι → L[X]) (H : L[X]) : Prop :=
  ∃ (A B : L[X]) (u v : ι → L[X]), B ≠ 0 ∧ A.natDegree ≤ B.natDegree ∧
    (∀ i, u i * v i ≠ 0) ∧
    ∀ δ : ι → Derivation ℤ L[X] L[X],
      B * (∏ i, u i * v i) * (ordinary δ f).det =
        A * H * (logarithmic δ u v).det

/-- Characteristic-zero logarithmic resolution input. It applies to
all polynomial maps meeting the complement of the coordinate divisors
of the power-sum map. No constancy or path cutoff is required. -/
def GenericInput (k : Fin t → ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (f : Fin (∑ j, k j) → L[X]),
    (∀ j, (∑ i, f i ^ k j) ≠ 0) → LogChart f (∏ j, ∑ i, f i ^ k j)

end BeyondBox.MomentGeometry
