module

public import BeyondBox.HyperTranslate.Dyadic
public import BeyondBox.HyperTranslate.Interface

/-!
# Inverse sums and the critical signed block criteria
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Targets (char progression)
open Filter
open scoped Topology ComplexConjugate

variable {Q : ℕ} [NeZero Q]

/-- Integer representatives after removing the exact gcd of the first coordinate. -/
def unitsIn (Q x U g : ℕ) : Finset ℕ :=
  (Ioc (x/g) ((x+U)/g)).filter fun w => w.Coprime Q

def inverse (a : ℤ) (w : ℕ) : ZMod Q := ((a:ZMod Q)*w)⁻¹

def inverseSum (a : ℤ) (x U g : ℕ) (t : ZMod Q) : ℂ :=
  ∑ w ∈ unitsIn Q x U g, char (-(t * inverse a w))

def dilates (a : ℤ) (x U g M : ℕ) (k : ZMod Q) : ℂ :=
  ∑ r ∈ segmentN M, inverseSum a x U g (k*(r:ZMod Q))

def rowCoeff (a : ℤ) (x U H K g : ℕ) (k : ZMod Q) : ℂ :=
  progression k H * dilates a x U g (K/g) k / ((K:ℂ)*Q)

def rowBlock (a : ℤ) (x U H K g Q X : ℕ) [NeZero Q] : ℝ :=
  ∑ k ∈ shell Q X, ‖rowCoeff a x U H K g k‖^2

def restrictedBlock (a : ℤ) (x U H K g Q X : ℕ) [NeZero Q]
    (S : Finset (ℕ × ℕ)) : ℂ :=
  (∑ k ∈ shell Q X, (‖progression k H‖ : ℂ)^2 *
    ∑ p ∈ S, inverseSum a x U g (k*(p.1:ZMod Q)) * conj (inverseSum a x U g (k*(p.2:ZMod Q)))) /
      ((K:ℂ)^2 * Q^2)

/-- The scale `D = q^(2/31+η)` controls the gcd and separation cutoffs. -/
def separated (M : ℕ) (D : ℝ) : Finset (ℕ × ℕ) :=
  (segmentN M ×ˢ segmentN M).filter fun p =>
    (M:ℝ)/D < |(p.1:ℝ)-p.2| ∧ (Nat.gcd p.1 p.2:ℝ) < D

def gapScale (q : ℕ) (η : ℝ) : ℝ := (q:ℝ)^(2/31+η)

def CriticalRange (q g X : ℕ) (η : ℝ) : Prop :=
  (g:ℝ) ≤ gapScale q η ∧ (q:ℝ)^(7/31-η) < X ∧
    (X:ℝ) < (q:ℝ)^(13/31+η)/g

def SignedBound (a : ℤ) (q x U H K : ℕ) (η B : ℝ) : Prop :=
  ∀ g : ℕ, g ∣ q → g ≤ K → ∀ [NeZero (q/g)], ∀ i ∈ levels (q/g),
    CriticalRange q g (2^i) η →
    ‖restrictedBlock a x U H K g (q/g) (2^i) (separated (K/g) (gapScale q η))‖ ≤ B

/-- A power saving in the unresolved signed block, uniform in the first translation.
Quantifying over every small exponent loss also covers the stated pure power bound. -/
def SignedCriterion : Prop :=
  ∃ η ρ : ℝ, 0 < η ∧ η < 1/31 ∧ 0 < ρ ∧
    ∀ (q H K : ℕ → ℕ) (a : ℕ → ℤ),
      Tendsto q atTop atTop → logScale q H (20/31) → logScale q K (9/31) →
      (∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : ℕ,
        SignedBound (a n) (q n) x (H n) (H n) (K n) η ((q n:ℝ)^(7/31-ρ+ε))

end BeyondBox.HyperTranslate
