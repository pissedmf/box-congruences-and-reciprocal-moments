module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

/-!
# Exceptional multipliers and full conductors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open Filter
open scoped ComplexConjugate

/-- The integer interval from one through its endpoint. -/
def initial (M : ℕ) : Finset ℤ := Icc 1 M

@[simp] theorem mem_initial {M : ℕ} {u : ℤ} :
    u ∈ initial M ↔ 1 ≤ u ∧ u ≤ M := mem_Icc

@[simp] theorem card_initial (M : ℕ) : (initial M).card = M := by
  simp [initial]

/-- The unweighted count, allowing all gcd strata. -/
def F (q : ℕ) (a : ℤ) (I J L : Finset ℤ) : ℕ :=
  ((I ×ˢ (J ×ˢ L)).filter fun t => (a * t.1 * t.2.1 : ℤ) ≡ t.2.2 [ZMOD q]).card

/-- Volume prediction in the full box. -/
def D (q M N K : ℕ) : ℝ := (M : ℝ) * N * K / q

/-- Relative error on initial intervals. -/
def E (q : ℕ) (a : ℤ) (M N K : ℕ) : ℝ :=
  (F q a (initial M) (initial N) (initial K) : ℝ) / D q M N K - 1

/-- Character sum on an integer interval or arbitrary finite set. -/
def S {q : ℕ} (χ : DirichletCharacter ℂ q) (I : Finset ℤ) : ℂ :=
  ∑ u ∈ I, χ (u : ZMod q)

/-- Three sums with the character on the target conjugated. -/
def weight {q : ℕ} (a : ℤ) (I J L : Finset ℤ) (χ : DirichletCharacter ℂ q) : ℂ :=
  χ (a : ZMod q) * S χ I * S χ J * conj (S χ L)

/-- Signed contribution of primitive characters, normalized as in C04, equation (3). -/
def P (q : ℕ) (a : ℤ) (M N K : ℕ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    weight a (initial M) (initial N) (initial K) χ).re / (D q M N K * q.totient)

/-- Unit representatives. -/
def units (q : ℕ) : Finset ℕ := (range q).filter (Nat.Coprime q ·)

/-- The exact multiplier mean. -/
def mean (q : ℕ) (I J L : Finset ℤ) : ℝ :=
  (∑ a ∈ units q, (F q a I J L : ℝ)) / q.totient

/-- Uniform end estimate in the range used to separate conductors. -/
def EndBound : Prop :=
  ∀ (C ε : ℝ), 1 ≤ C → 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ (M K q : ℕ) (a : ℤ), (N : ℝ) / C ≤ M → (M : ℝ) ≤ C * N →
      0 < K → 0 < q → q ≤ M * N → IsCoprime a (q : ℤ) →
      |E q a M N K| ≤ (N : ℝ) ^ ε * (N + K + (N : ℝ) ^ 2 / q) / D q M N K

/-- Rough-conductor approximation, uniformly for all positive target lengths. -/
def MobBound : Prop :=
  ∀ (C ε : ℝ), 1 ≤ C → 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ (M K q : ℕ) (a : ℤ), (N : ℝ) / C ≤ M → (M : ℝ) ≤ C * N →
      0 < K → 0 < q → q ≤ M * N → IsCoprime a (q : ℤ) →
      ∀ z : ℝ, 1 < z → (∀ p ∈ q.primeFactors, z ≤ (p : ℝ)) → 1 < q →
      |P q a M N K - ∑ f ∈ q.divisors, (ArithmeticFunction.moebius (q / f) : ℝ) *
        E f a M N K| ≤ (N : ℝ) ^ ε / z

end BeyondBox.MultiplierMoment
