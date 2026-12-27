module

public import BeyondBox.PowerJets.Criterion
public import BeyondBox.MomentGeometry.Charts
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# From logarithmic differentials along a lifted arc to the cleared chart identity
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix BeyondBox.MomentGeometry
open scoped Classical

namespace BeyondBox.PowerJets

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Field L]

/-- In the reciprocal coordinate `T`, the rational function `A(1/T)/B(1/T)`
agrees with a quotient `r/s` whose denominator is a unit at zero. -/
def RegularAtInfinity (A B : L[X]) : Prop :=
  ∃ r s : L[X], s.coeff 0 ≠ 0 ∧
    X^B.natDegree * (A.reverse * s) = X^A.natDegree * (B.reverse * r)

theorem RegularAtInfinity.degree {A B : L[X]} (h : RegularAtInfinity A B) :
    A.natDegree ≤ B.natDegree := by
  obtain ⟨r,s,hs,e⟩ := h
  by_contra! hgt
  have hA : A ≠ 0 := by
    rintro rfl
    simp at hgt
  have hd : X^(B.natDegree+1) ∣ X^B.natDegree * (A.reverse * s) := by
    rw [e]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero), X_dvd_iff,
    mul_coeff_zero, coeff_zero_reverse] at hd
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA) hs hd

/-- Data from local coordinates `u/v` on a resolution. The transition from
logarithmic to ordinary differentials is `J * diag(u v) / D`. Here we use
a common denominator and the numerator of each logarithmic differential. -/
structure Frame (f : ι → L[X]) where
  u : ι → L[X]
  v : ι → L[X]
  D : L[X]
  J : Matrix ι ι L[X]
  denominator_ne : D ≠ 0
  coordinates_ne : ∀ i, u i * v i ≠ 0
  differential : ∀ (δ : Derivation ℤ L[X] L[X]) (i : ι),
    D * δ (f i) = ∑ j, J i j * logNum δ (u j) (v j)

variable {f : ι → L[X]}

def Frame.numerator (W : Frame f) := W.J.det * ∏ i, W.u i * W.v i

def Frame.denominator (W : Frame f) (H : L[X]) := W.D ^ Fintype.card ι * H

/-- External log resolution and chart realization, stated uniformly for
rational homogeneous hypersurfaces of degree the ambient dimension. The
top form divided by the defining polynomial has regular coefficient in
the logarithmic frame along the lifted arc at infinity. -/
def ResolutionInput (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ H : Form ι, H ≠ 0 → H.IsHomogeneous (Fintype.card ι) → LogCanonical H →
    ∀ (L : Type) [Field L] [CharZero L] (f : ι → L[X]), along f H ≠ 0 →
      ∃ W : Frame f, RegularAtInfinity W.numerator (W.denominator (along f H))

theorem Frame.chart (W : Frame f) {H : L[X]} (hH : H ≠ 0)
    (h : RegularAtInfinity W.numerator (W.denominator H)) : LogChart f H := by
  refine ⟨W.numerator, W.denominator H, W.u, W.v,
    mul_ne_zero (pow_ne_zero _ W.denominator_ne) hH, h.degree, W.coordinates_ne, ?_⟩
  intro δ
  have hmat : W.D • ordinary δ f = W.J * logarithmic δ W.u W.v := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    exact W.differential (δ j) i
  have hdet := congrArg Matrix.det hmat
  rw [det_smul, det_mul] at hdet
  calc
    _ = (∏ i, W.u i * W.v i) * H * (W.D ^ Fintype.card ι * (ordinary δ f).det) := by
      unfold Frame.denominator
      ac_rfl
    _ = _ := by
      rw [hdet, Frame.numerator]
      ac_rfl

end BeyondBox.PowerJets
