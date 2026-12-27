module

public import BeyondBox.ExpansionReduction.Base
public import BeyondBox.Osculation.Tests
public import BeyondBox.ArithmeticChart.Scalar

/-!
# Strict projected boxes and regular plane sites
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate


abbrev PlaneRows := Singles (Fin 2)

def coord {p : ℕ} (y : Values PlaneRows p) (i : Fin 2) : ZMod p := y i ()

def Regular {p : ℕ} [Fact p.Prime] (k : ℕ) (G : MvPolynomial (Fin 2) (ZMod p))
    (z : Fin 2 → ZMod p) : Prop :=
  MvPolynomial.eval z G = 0 ∧
  (∃ i, MvPolynomial.eval z (MvPolynomial.pderiv i G) ≠ 0) ∧
  ∀ κ : Fin 2 → ℕ, 0 < κ 0 + κ 1 → (∀ i, κ i ≤ k) →
    ¬ Osculation.Exceptional (G.map (up p)) (up p ∘ z) κ

/-- Strict two-row comparison on proper boxes, after deleting the fixed
finite tests. The tests, cutoff and coefficient are uniform in the prime. -/
def StrictBoxes (D : Fin 2 → Type) [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (d : ℕ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ θ : Fin 2 → ℝ, (∀ i, 0 < θ i) →
    (∀ i, ∃ q : ℚ, θ i = q) → θ 0 + θ 1 < 1 →
  ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ (p : ℕ) [Fact p.Prime] (g : ∀ i, Widths (D i))
      (a : Maps D PlaneRows p) (b : Values PlaneRows p),
    (∀ i, Set.InjOn (a i) (g i).grid) →
    (∀ i, ((g i).grid.card : ℝ) ≤ (p:ℝ)^θ i) →
    ∀ G : MvPolynomial (Fin 2) (ZMod p), G.totalDegree ≤ d →
    ∀ E ⊆ productGrid g, (∀ x ∈ E, Regular k G (coord (observe a b x))) →
      (E.card : ℝ) ≤ C * (p:ℝ)^α

end BeyondBox.PlaneEstimate
