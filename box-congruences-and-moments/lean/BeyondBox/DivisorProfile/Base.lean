module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Centered divisors and dyadic Fourier bands
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.DivisorProfile

/-- Exponential with the Fourier convention of C09. -/
def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Half-open bands avoid counting common boundaries twice. -/
def bandSet (k : ℕ) : Set ℝ := {t | 2 ^ k < |t| ∧ |t| ≤ 2 ^ (k+1)}

def band (k : ℕ) (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in bandSet k, F t * phase (t*x)

def bandNorm (k : ℕ) (F : ℝ → ℂ) : ℝ := ⨆ x : ℝ, ‖band k F x‖

def stopBand (b₀ X : ℝ) : ℕ := Nat.log 2 ⌊(Real.log X) ^ b₀⌋₊ + 1

def divPos (r : ℕ) (X : ℝ) (n d : ℕ) : ℝ :=
  (Real.log d - (r : ℝ) / 2 * Real.log n) / Real.log X

def divFT (r : ℕ) (X : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ((↑(n^r).divisors.card : ℂ)⁻¹ * ∑ d ∈ (n^r).divisors, phase (-t * divPos r X n d))

def tailSum (b₀ X : ℝ) (k : ℕ) (F : ℝ → ℂ) : ℝ :=
  ∑ j ∈ Ico k (stopBand b₀ X), bandNorm j F

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Dyadic tail input of C09, equation (tail). -/
def BandTail (μ : Measure Ω) (n : ℝ → Ω → ℕ) (r : ℕ) (b₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ k : ℕ in atTop, ∀ᶠ X : ℝ in atTop,
      μ.real {ω | ε < tailSum b₀ X k (divFT r X (n X ω))} ≤ δ

/-- Uniform random integer for every sufficiently large real cutoff. -/
def UniformInteger (μ : Measure Ω) (n : ℝ → Ω → ℕ) : Prop :=
  ∀ᶠ X : ℝ in atTop, Measurable (n X) ∧
    (∀ᵐ ω ∂μ, n X ω ∈ Icc 1 ⌊X⌋₊) ∧
      ∀ d ∈ Icc 1 ⌊X⌋₊, μ.real {ω | n X ω = d} = (↑⌊X⌋₊ : ℝ)⁻¹

end BeyondBox.DivisorProfile
