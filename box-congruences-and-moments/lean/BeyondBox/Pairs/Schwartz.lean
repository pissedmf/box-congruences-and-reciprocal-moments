module

public import BeyondBox.Pairs.Inverse
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Mathlib Fourier inversion in angular units for smooth compactly supported functions
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter MeasureTheory
open scoped Topology

namespace Fourier

open scoped SchwartzMap FourierTransform ContDiff

theorem symmetric {g : ℝ → ℂ} (h : Integrable g) (hc : Continuous g) :
    Tendsto (fun a => ∫ t in (0:ℝ)..a, g t + g (-t)) atTop (𝓝 (∫ t, g t)) := by
  refine (intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot
    (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id)).congr ?_
  intro a
  change (∫ t in -a..a, g t) = _
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous (fun t => g (-t)) from hc.comp continuous_neg).intervalIntegrable _ _),intervalIntegral.integral_comp_neg,
    neg_zero,add_comm,intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

theorem inverse (f : 𝓢(ℝ,ℂ)) :
    Inverts (fun x => f (x / (2*π))) (𝓕 f : 𝓢(ℝ,ℂ)) := by
  intro x
  let g (t : ℝ) := (𝓕 f) t * wave (t*x)
  have hg : Continuous g := by unfold g wave; fun_prop
  have hi : Integrable g := by
    refine (show Integrable (𝓕 f : 𝓢(ℝ,ℂ)) from (𝓕 f).integrable).mono hg.aestronglyMeasurable ?_
    exact Eventually.of_forall fun t => by simp [g]
  have he : (∫ t, g t) = f (x / (2*π)) := by
    have hx : (𝓕⁻ (⇑(𝓕 f : 𝓢(ℝ,ℂ)))) (x/(2*π)) = f (x/(2*π)) := by
      rw [← SchwartzMap.fourierInv_coe,FourierPair.fourierInv_fourier_eq]
    rw [← hx,Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.inner_apply,show 2 * π * (t * (x / (2*π))) = t*x by field_simp,smul_eq_mul,mul_comm]
    rfl
  dsimp only
  rw [← he]
  exact symmetric hi hg

theorem scaled {F : ℝ → ℂ} (hc : HasCompactSupport F) (hd : ContDiff ℝ ∞ F) :
    ∃ W : 𝓢(ℝ,ℂ), Inverts F W := by
  have hs : HasCompactSupport (fun x => F (x*(2*π))) :=
    hc.comp_homeomorph (Homeomorph.mulRight₀ _ (by positivity))
  let f := hs.toSchwartzMap (by fun_prop)
  refine ⟨𝓕 f,?_⟩
  have hh : (fun x => f (x / (2*π))) = F := by
    funext x
    change F (x / (2*π) * (2*π)) = F x
    rw [div_mul_cancel₀ _ (by positivity)]
  exact hh ▸ inverse f

end Fourier

end BeyondBox.Pairs
