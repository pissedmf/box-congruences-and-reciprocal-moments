module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Range

/-!
# Arithmetic data for the rectangular billiard law
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- Ford's exponent. -/
def c : ℝ := 1 - (1 + log (log 2)) / log 2

/-- Dyadic scale, viewed in the reals. -/
def X (i : ℕ) : ℝ := 2 ^ i

def density (i : ℕ) : ℝ := (i : ℝ) ^ (-c) * (log i) ^ (-(3 / 2 : ℝ))

def goodPairs (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ B).filter fun p => p.1.Coprime p.2

def Balanced (i n : ℕ) : Prop :=
  ∃ u v : ℕ, n = u * v ∧
    √(X i) ≤ u ∧ (u : ℝ) ≤ 11 / 10 * √(X i) ∧
    √(X i) ≤ v ∧ (v : ℝ) ≤ 11 / 10 * √(X i)

def intervalDivisors (x y : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊ + 1)).filter fun n => 0 < n ∧
    ∃ d : ℕ, d ∣ n ∧ y < d ∧ (d : ℝ) ≤ 2 * y

/-- Upper bound of Ford, Theorem 1(v), in the doubling interval case. -/
def FordUpper : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 100 ≤ y → y ^ 2 ≤ x →
    ((intervalDivisors x y).card : ℝ) ≤ C * x * (log y) ^ (-c) *
      (log (log y)) ^ (-(3 / 2 : ℝ))

def binScale (T : ℝ) (l : ℕ) : ℝ := T * 2 ^ l

def prefixBound (m l : ℕ) : ℝ :=
  (2 : ℝ) ^ (-c * l) / ((l : ℝ) + 1) ^ (3 / 2 : ℝ) *
    (1 + ((m - l : ℕ) : ℝ)) ^ 2 *
    (1 / log 2) ^ ((1 / 20 : ℝ) * ((m - l : ℕ) : ℝ))

def Rough (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → z < p

/-- A prefix of every selected product, including the empty prefix. -/
structure PrefixData (B : Finset ℕ) (m : ℕ) (T K R : ℝ) where
  A : ℕ → Finset ℕ
  one : 1 ∈ A 0
  pos : ∀ l ≤ m, ∀ a ∈ A l, 0 < a
  height : ∀ l ≤ m, ∀ a ∈ A l,
    log a ≤ K * (1 + ((m - l : ℕ) : ℝ)) * binScale T l
  mass : ∀ l ≤ m,
    (∑ a ∈ A l, 1 / (a : ℝ)) / binScale T l ≤ R * prefixBound m l
  cover : ∀ l ≤ m, ∀ n ∈ B,
    ∃ a ∈ A l, a ∣ n ∧ Rough (exp (binScale T l)) (n / a)

/-- A table at one scale with separated prime ranges. -/
structure Table (i : ℕ) (T K R ξ δ : ℝ) where
  B : Finset ℕ
  m : ℕ
  scale : binScale T m ≤ ξ * log (X i)
  maximal : ξ * log (X i) < binScale T (m + 1)
  balanced : ∀ n ∈ B, Balanced i n
  lower : δ * (X i * density i) ^ 2 ≤ ((goodPairs B).card : ℝ)
  prefixes : PrefixData B m T K R

/-- The input from the multiplication table construction.
The range parameter may be chosen after the height constant. -/
def Tables : Prop :=
  ∃ T K : ℝ, 1 ≤ T ∧ 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
    ∃ ξ R δ : ℝ, 0 < ξ ∧ ξ ≤ ε ∧ 0 < R ∧ 0 < δ ∧
      ∀ᶠ i in atTop, Nonempty (Table i T K R ξ δ)

end BeyondBox.BilliardLaw
