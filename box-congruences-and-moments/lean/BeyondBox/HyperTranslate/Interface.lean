module

public import BeyondBox.Hyperbola.Transform

/-!
# The translation moment criteria and uniform square law
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size Pairs.Hyperbola
open scoped Topology

/-- The scale `H = q^(b+o(1))`. We separately require the moduli to tend to infinity. -/
def logScale (q H : ℕ → ℕ) (b : ℝ) : Prop :=
  Tendsto (fun n => Real.log (H n) / Real.log (q n)) atTop (𝓝 b)

/-- Total number of solutions over the initial residue interval. -/
def rectSum (a : ℤ) (q U H K x y : ℕ) : ℝ :=
  ∑ r ∈ segmentN K, count a r q x (x+(U:ℝ)) y (y+(H:ℝ))

def squareSum (a : ℤ) (q H K x y : ℕ) : ℝ :=
  rectSum a q H H K x y

def mass (q U H : ℕ) : ℝ := (U:ℝ)*H/q

def delta (a : ℤ) (q U H K x y : ℕ) : ℝ :=
  rectSum a q U H K x y / K - mass q U H

/-- Unnormalised sum over all ordered pairs of translations. -/
def fourth (a : ℤ) (q H K : ℕ) : ℝ :=
  ∑ x ∈ range q, ∑ y ∈ range q, delta a q H H K x y ^ 4

/-- Unnormalised sum over the second translation, with the first one held fixed. -/
def row (a : ℤ) (q U H K x : ℕ) : ℝ :=
  ∑ y ∈ range q, delta a q U H K x y ^ 2

/-- Criterion (F). Both sides of the asymptotic inequality are multiplied by `q^2`. -/
def FourthCriterion (b c : ℝ) : Prop :=
  ∀ (q H K : ℕ → ℕ) (a : ℕ → ℤ),
    Tendsto q atTop atTop → logScale q H b → logScale q K c →
    (∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      fourth (a n) (q n) (H n) (K n) ≤
        ε * ((H n : ℝ)^2 * mass (q n) (H n) (H n)^4)

/-- Criterion (R). Both sides of the asymptotic inequality are multiplied by `q`. -/
def RowCriterion (b c : ℝ) : Prop :=
  ∀ (q H K : ℕ → ℕ) (a : ℕ → ℤ),
    Tendsto q atTop atTop → logScale q H b → logScale q K c →
    (∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : ℕ,
      row (a n) (q n) (H n) (H n) (K n) x ≤
        ε * ((H n : ℝ) * mass (q n) (H n) (H n)^2)

/-- Uniform asymptotic for the total square count. -/
def SquareLaw (b c : ℝ) : Prop :=
  ∀ (q H K : ℕ → ℕ) (a : ℕ → ℤ),
    Tendsto q atTop atTop → logScale q H b → logScale q K c →
    (∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x y : ℕ,
      |squareSum (a n) (q n) (H n) (K n) x y - (K n : ℝ)*(H n : ℝ)^2/q n| ≤
        ε * ((K n : ℝ)*(H n : ℝ)^2/q n)

def OriginLaw (P : (ℕ → ℕ) → (ℕ → ℤ) → Prop) (b c : ℝ) : Prop :=
  ∀ (q H₁ H K : ℕ → ℕ) (a : ℕ → ℤ),
    Tendsto q atTop atTop → logScale q H b → logScale q K c →
    (∀ᶠ n in atTop, IsCoprime (a n) (q n : ℤ)) → P q a →
    ∀ A : ℝ, 0 < A → Tendsto (fun n => (H₁ n : ℝ) / H n) atTop (𝓝 A) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(∑ r ∈ segmentN (K n), count (a n) r (q n) 0 (H₁ n) 0 (H n)) -
        (K n : ℝ)*H₁ n*H n/q n| ≤ ε * ((K n : ℝ)*H₁ n*H n/q n)

end BeyondBox.HyperTranslate
