module

public import BeyondBox.QuotientLift.Units
public import BeyondBox.WeightedDiagonal.Values
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Passing from the weighted sieve to admissible ideals
-/

@[expose] public section

noncomputable section

open Function Equiv
open scoped Classical

namespace BeyondBox.QuotientLift

open Filter NumberField OAI.NumberTheory.Vojta

/-- Each degree-k box carries the geometric models and sieve inputs of
the weighted-value theorem. P specifies the admissible ideal and its
orbitwise arithmetic conditions. -/
structure OrbitBox (K : Type) [Field K] [NumberField K] (P : Ideal (𝓞 K) → Prop) where
  c : ℝ
  d : ℝ
  lo : ℝ
  hi : ℝ
  cp : 0 < c
  dp : 0 < d
  lp : 0 < lo
  R : WeightedDiagonal.Point (Module.finrank ℚ K) → 𝓞 K
  model : WeightedDiagonal.ParameterBox R (fun x ↦ Ideal.absNorm (principal K x)) c d
  good : ∀ᶠ H : ℝ in atTop, ∀ x ∈ model.B H, model.sieve.Clean x →
    (∀ φ : K →+* ℂ, lo * H ^ 9 ≤ ‖φ (R x)‖ ∧ ‖φ (R x)‖ ≤ hi * H ^ 9) ∧
    P (principal K (R x))

/-- Distinct principal ideals, normalized to the common scale H^k. -/
theorem OrbitBox.abundant {K : Type} [Field K] [NumberField K] {P : Ideal (𝓞 K) → Prop}
    (B : OrbitBox K P) (v : TruncatedHeightInequality) :
    Abundance (fun I : {J : Ideal (𝓞 K) // P J} ↦ Ideal.absNorm I.val) := by
  let good (H : ℝ) (x : 𝓞 K) :=
    (∀ φ : K →+* ℂ, B.lo * H ^ 9 ≤ ‖φ x‖ ∧ ‖φ x‖ ≤ B.hi * H ^ 9) ∧
      P (principal K x)
  have hk : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  obtain ⟨c,hc,h⟩ := WeightedDiagonal.weighted_values v hk B.model good B.good
  refine abundance_ideals K hk hc B.cp B.dp B.lp (f := B.hi) P Ideal.absNorm ?_
  filter_upwards [h] with H hh
  obtain ⟨S,hS,hx⟩ := hh
  refine ⟨S,hS,fun x hs ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hx x hs
  exact ⟨h₃,h₁,h₂,h₄⟩
end BeyondBox.QuotientLift
