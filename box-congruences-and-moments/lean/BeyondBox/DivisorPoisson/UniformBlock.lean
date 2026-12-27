module

public import BeyondBox.DivisorPoisson.Kernel
public import BeyondBox.DivisorPoisson.Rates
public import Mathlib.Tactic.LinearCombination

/-!
# Oscillation from the uniform locations of a Poisson process
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile MeasureTheory Real

/-- Integration by parts for a logarithmically uniform position. -/
theorem interval_phase {B v : ℝ} (hB : 0 < B) (hv : v ≠ 0) :
    ‖∫ s in (0:ℝ)..B, phase (-v * exp (-s))‖ ≤ (B+2) * exp B / |v| := by
  let K := 2 * (Real.pi:ℂ) * Complex.I
  let f (s : ℝ) := phase (-v * exp (-s))
  let g (s : ℝ) := (exp s:ℂ) * f s
  have hi : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hd (s : ℝ) : HasDerivAt g (g s + K*v*f s) s := by
    have ha : HasDerivAt (fun t => -v * exp (-t)) (v * exp (-s)) s := by
      simpa using (((hasDerivAt_id' s).neg.exp).const_mul (-v))
    have hf : HasDerivAt f (f s * (K * (↑(v * exp (-s)):ℂ))) s :=
      (ha.ofReal_comp.const_mul K).cexp
    have h := (Real.hasDerivAt_exp s).ofReal_comp.mul hf
    have he : (exp s:ℂ) * (exp (-s):ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← exp_add, add_neg_cancel, exp_zero, Complex.ofReal_one]
    convert h using 1
    unfold g
    rw [Complex.ofReal_mul]
    linear_combination -K * (v:ℂ) * f s * he
  have hder : (∫ s in (0:ℝ)..B, g s + K*v*f s) = g B - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((hg.add (continuous_const.mul hi)).intervalIntegrable _ _)
  have hs : Continuous (fun s => K*v*f s) := continuous_const.mul hi
  rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _)
    (hs.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hder
  have he : K*v * (∫ s in (0:ℝ)..B, f s) =
      g B - g 0 - (∫ s in (0:ℝ)..B, g s) := by
    rw [← hder, add_sub_cancel_left]
  have hnorm (s : ℝ) : ‖g s‖ = exp s := by
    simp only [g, f, norm_mul, norm_phase, mul_one, Complex.norm_real, norm_eq_abs,
      abs_of_pos (exp_pos _)]
  have hb : ‖∫ s in (0:ℝ)..B, g s‖ ≤ exp B * B := by
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := B) (C := exp B) (f := g) (by
        intro s hs
        rw [Set.uIoc_of_le hB.le] at hs
        rw [hnorm]
        exact exp_le_exp.mpr hs.2)
    simpa [abs_of_pos hB] using ht
  have hk : 1 ≤ ‖K‖ := by
    simp only [K, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    linarith [Real.pi_gt_three]
  rw [le_div_iff₀ (abs_pos.mpr hv), mul_comm _ |v|]
  refine le_trans (mul_le_mul_of_nonneg_right (show |v| ≤ ‖K*v‖ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hk) (norm_nonneg _)) ?_
  change ‖K*v‖ * ‖∫ s in (0:ℝ)..B, f s‖ ≤ _
  rw [← norm_mul, he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hb).trans ?_)
  rw [hnorm, hnorm, exp_zero]
  linarith [one_le_exp_iff.mpr hB.le]

def blockLocation (B : ℝ) : Measure ℝ :=
  (ENNReal.ofReal B)⁻¹ • volume.restrict (Set.Ioc 0 B)

namespace Rates

variable {r : ℕ} {b C : ℝ} (p : Rates r b C)

abbrev locations : Measure ℝ := blockLocation p.B

instance : IsProbabilityMeasure p.locations where
  measure_univ := by
    rw [locations, blockLocation, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr p.hB) ENNReal.ofReal_ne_top

theorem location_phase {v : ℝ} (hv : v ≠ 0) :
    ‖∫ s, phase (-v * exp (-s)) ∂p.locations‖ ≤
      (p.B+2) * exp p.B / p.B / |v| := by
  rw [locations, blockLocation, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal p.hB.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr p.hB), ← intervalIntegral.integral_of_le p.hB.le]
  exact (mul_le_mul_of_nonneg_left (interval_phase p.hB hv)
    (inv_pos.mpr p.hB).le).trans (le_of_eq (by ring))

end Rates

end BeyondBox.DivisorPoisson
