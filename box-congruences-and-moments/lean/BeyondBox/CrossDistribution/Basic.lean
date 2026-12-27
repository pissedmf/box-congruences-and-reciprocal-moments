module

public import BeyondBox.CrossBase.Main
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Two standard exponential-sum estimates and a checked Dirichlet approximation
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.CrossBase
open scoped Classical

namespace BeyondBox.CrossDistribution

/-- The unnormalized exponential sum with period one. -/
def expo (S : Finset ℕ) (f : ℕ → ℝ) : ℂ :=
  ∑ m ∈ S, Complex.exp (((2 * Real.pi * f m : ℝ) : ℂ) * Complex.I)

/-- The one-dimensional Erdős–Turán inequality, restricted to tests [0,b).
The constant is absolute and S is the finite index set of the sequence. -/
def ErdosTuran : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ S : Finset ℕ, 0 < S.card → ∀ f : ℕ → ℝ, ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
    ∀ J : ℕ, 0 < J →
    |(∑ m ∈ S, if Int.fract (f m) < b then (1:ℝ) else 0) - (S.card:ℝ) * b| ≤
      C * ((S.card:ℝ)/J + ∑ k ∈ Icc 1 J, (k:ℝ)⁻¹ * ‖expo S (fun m => k * f m)‖)

/-- Quadratic Weyl inequality on consecutive integers. The displayed fraction is reduced
by the rational type. The implied constant may depend only on ε. -/
def Weyl : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 1 ≤ C ∧ ∀ a b : ℕ, a < b →
    ∀ α β γ : ℝ, ∀ q : ℚ, |α - q| ≤ 1/(q.den:ℝ)^2 →
    let M := ((Ico a b).card:ℝ)
    ‖expo (Ico a b) (fun m => α * (m:ℝ)^2 + β*m + γ)‖ ≤
      C * M * M^ε * Real.sqrt (1/(q.den:ℝ) + 1/M + (q.den:ℝ)/M^2)

/-- Finite Dirichlet approximation in reduced rational form. -/
def Dirichlet : Prop :=
  ∀ α : ℝ, ∀ D : ℕ, 0 < D →
    ∃ q : ℚ, |α - q| ≤ 1 / (((D:ℝ) + 1) * q.den) ∧ q.den ≤ D

theorem dirichlet : Dirichlet := fun α _ h => Real.exists_rat_abs_sub_le_and_den_le α h

/-- The same bound applies to the initial count, to sieved subprogressions,
and to a choice of lift. -/
def Distribution (K : ℝ) (P : ℕ) : Prop :=
  ∀ᶠ T : ℝ in atTop, ∀ s : Scale, T ≤ s.t → ∀ j θ r v n : ℕ,
    0 < r → 0 < v → (v:ℝ) ≤ s.t^270 → s.R ≤ n → r.Coprime P → (r*P).Coprime n →
    ¬ Resonant s P j θ r v n →
    ∀ S : Finset Row, (∀ x, x ∈ S ↔ Test K s P j θ r v n x) →
      |(S.card:ℝ) - K*s.H*s.W / ((r:ℝ)*v*(P:ℝ)^2*(n:ℝ)^2)| ≤
        s.W / ((v:ℝ)*s.t^14)

end BeyondBox.CrossDistribution
