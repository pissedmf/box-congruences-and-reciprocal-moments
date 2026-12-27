module

public import BeyondBox.StructuredEnergy.Radial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The precise finite-order Hecke inputs and the shifted integral estimate
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {p H : ℕ} [Fact p.Prime] {τ : ZMod p}

/-- Representatives (m+1)+i n with m,n nonnegative count all nonzero integral
ideals of the Gaussian integers exactly once. The prime of reduction is omitted
by extending the residue character by zero. -/
def rayTerm (τ : ZMod p) (χ : DirichletCharacter ℂ p) (s : ℂ) (w : ℕ × ℕ) : ℂ :=
  χ ((w.1 + 1 : ZMod p) + τ * w.2) / (((w.1 : ℂ) + 1)^2 + (w.2 : ℂ)^2) ^ s

def Continuation (τ : ZMod p) (χ : DirichletCharacter ℂ p) (L : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ L {s | 0 < s.re} ∧
    ∀ s : ℂ, 1 < s.re → HasSum (rayTerm τ χ s) (L s)

def CriticalZeros (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → s.re = 1/2

/-- GRH restricted to the ray characters used here. -/
def HeckeGRH (τ : ZMod p) : Prop :=
  ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ τ = 1 →
    ∀ L, Continuation τ χ L → CriticalZeros L

/-- Chandee, Corollary 1.1, in its Lindelöf consequence for degree two
finite-order characters, with 0 < δ ≤ 1. -/
def ChandeeEstimate (τ : ZMod p) (δ C : ℝ) : Prop :=
  ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ τ = 1 →
    ∀ L, Continuation τ χ L → CriticalZeros L → ∀ t : ℝ,
    ‖L (1/2 + t * Complex.I)‖ ≤ C * (p:ℝ) ^ δ * (2 + |t|)^2

/-- Standard smooth Mellin inversion after shifting the contour from 2 to 1/2.
The kernel incorporates the scale and the factor 1/(2π). The moment bound
refers solely to the test function and is independent of the character. -/
def MellinShift (τ : ZMod p) (H : ℕ) (A : ℝ) : Prop :=
  ∃ (V : ℤ → ℝ) (K : ℝ → ℂ), Cutoff H V ∧
    Integrable (fun t => (2 + |t|)^2 * ‖K t‖) ∧
    (∫ t, (2 + |t|)^2 * ‖K t‖) ≤ A * H ∧
    ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ τ = 1 →
      ∃ L, Continuation τ χ L ∧
        idealSum τ H V χ = ∫ t : ℝ, L (1/2 + t * Complex.I) * K t

theorem hecke_estimate {δ C A : ℝ} (hc : 0 ≤ C) (hg : HeckeGRH τ)
    (hl : ChandeeEstimate τ δ C) (hm : MellinShift τ H A) :
    ∃ V, Cutoff H V ∧
      ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ τ = 1 →
        ‖idealSum τ H V χ‖ ≤ C * (p:ℝ)^δ * (A * H) := by
  obtain ⟨V,K,hv,hk,ha,hi⟩ := hm
  refine ⟨V,hv,?_⟩
  intro χ hχ he
  obtain ⟨L,hL,hid⟩ := hi χ hχ he
  have hb := hl χ hχ he L hL (hg χ hχ he L hL)
  rw [hid]
  calc
    _ ≤ ∫ t : ℝ, C * (p:ℝ)^δ * ((2 + |t|)^2 * ‖K t‖) := by
      apply norm_integral_le_of_norm_le (hk.const_mul _)
      filter_upwards with t
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
    _ = C * (p:ℝ)^δ * ∫ t, (2 + |t|)^2 * ‖K t‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem hecke_comparison {δ C A : ℝ} {W : Finset (ZMod p)}
    (hc : 0 ≤ C) (ha : 0 ≤ A) (hτ : τ ^ 2 = -1) (hH : 0 < H)
    (hg : HeckeGRH τ) (hl : ChandeeEstimate τ δ C) (hm : MellinShift τ H A)
    (hw : 0 ∉ W) :
    (p.totient : ℝ) * (diff (progression τ H)).mulEnergy W ≤
      (24 * (H:ℝ)^2) ^ 2 * (W.card:ℝ)^2 +
        (4 * (C * (p:ℝ)^δ * (A * H)))^2 * ((p.totient : ℝ) * W.card) := by
  obtain ⟨V,hv,hb⟩ := hecke_estimate hc hg hl hm
  exact gaussian_compare hτ hH hv (by positivity) hw hb

end BeyondBox.StructuredEnergy
