module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A diagonal trace estimate on the unit square
-/

@[expose] public section

noncomputable section

open MeasureTheory intervalIntegral
open scoped Classical

namespace BeyondBox.SphereRestriction

private lemma unit_variance {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ s in (0:ℝ)..1, f s) ^ 2 ≤ ∫ s in (0:ℝ)..1, f s ^ 2 := by
  let a := ∫ s in (0:ℝ)..1, f s
  have hi : IntervalIntegrable (fun s => 2 * a * f s) volume 0 1 :=
    (hf.intervalIntegrable _ _).const_mul _
  have hj : IntervalIntegrable (fun _ : ℝ => a ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h := integral_mono_on zero_le_one (hi.sub hj) ((hf.pow 2).intervalIntegrable _ _)
    (fun s _ => by dsimp; nlinarith [sq_nonneg (a - f s)])
  rw [integral_sub hi hj, intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at h
  simp only [sub_zero, one_smul, Pi.pow_apply] at h
  unfold a at h
  nlinarith

private lemma slice {f g : ℝ → ℂ} (hg : Continuous g)
    (hd : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖f t‖ ^ 2 ≤ 2 * ‖f 0‖ ^ 2 + 2 * ∫ s in (0:ℝ)..1, ‖g s‖ ^ 2 := by
  have hft := integral_eq_sub_of_hasDerivAt (f := f) (f' := g) (a := 0) (b := t)
    (fun s hs => hd s (Set.Icc_subset_Icc le_rfl ht.2 (Set.uIcc_of_le ht.1 ▸ hs)))
    (hg.intervalIntegrable _ _)
  have h : ‖f t - f 0‖ ≤ ∫ s in (0:ℝ)..1, ‖g s‖ := by
    rw [← hft]
    exact (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hg.norm.intervalIntegrable _ _))
  have hh := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (unit_variance hg.norm)
  have htri : ‖f t‖ ≤ ‖f 0‖ + ‖f t - f 0‖ := by
    simpa using norm_add_le (f 0) (f t - f 0)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖f 0‖ - ‖f t - f 0‖)]

private lemma square_integrable {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    IntegrableOn (Function.uncurry f) (Set.uIoc (0:ℝ) 1 ×ˢ Set.uIoc (0:ℝ) 1) := by
  rw [Set.uIoc_of_le zero_le_one]
  exact (hf.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma outer_integrable {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    IntervalIntegrable (fun t => ∫ s in (0:ℝ)..1, f t s) volume 0 1 := by
  have hi := square_integrable hf
  rw [Set.uIoc_of_le zero_le_one, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hi
  simp_rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integral_of_le zero_le_one]
  exact hi.integral_prod_left

/-- Control a diagonal restriction by an initial slice and the energy in the
second coordinate. This version only requires one derivative. -/
theorem trace_estimate {F G : ℝ → ℝ → ℂ} {X Y : ℝ}
    (hf : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hd : ∀ t : ℝ, ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt (F t) (G t s) s)
    (hx : (∫ t in (0:ℝ)..1, ‖F t 0‖ ^ 2) ≤ X)
    (hy : ∀ s ∈ Set.Icc (0:ℝ) 1, (∫ t in (0:ℝ)..1, ‖G t s‖ ^ 2) ≤ Y) :
    (∫ t in (0:ℝ)..1, ‖F t t‖ ^ 2) ≤ 2 * X + 2 * Y := by
  have hdiag : Continuous (fun t => F t t) :=
    hf.comp (continuous_id.prodMk continuous_id)
  have hzero : Continuous (fun t => F t 0) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have hi := ((hzero.norm.pow 2).intervalIntegrable (μ := volume) 0 1).const_mul 2
  have hcG : Continuous (Function.uncurry (fun t s => ‖G t s‖ ^ 2)) := by
    simpa only [Pi.pow_def] using! hg.norm.pow 2
  have hj := (outer_integrable hcG).const_mul 2
  have h := integral_mono_on zero_le_one ((hdiag.norm.pow 2).intervalIntegrable _ _) (hi.add hj)
    (fun t ht => slice (f := F t) (g := G t)
      (hg.comp (continuous_const.prodMk continuous_id)) (hd t) ht)
  rw [integral_add hi hj, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_intervalIntegral_swap (square_integrable hcG)] at h
  simp only [Pi.pow_apply] at h
  have hc : Continuous (Function.uncurry (fun s t => ‖G t s‖ ^ 2)) :=
    hcG.comp (continuous_snd.prodMk continuous_fst)
  have hb := integral_mono_on zero_le_one (outer_integrable hc)
    (continuous_const.intervalIntegrable _ _) hy
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hb
  exact h.trans (add_le_add (by gcongr) (by gcongr))

end BeyondBox.SphereRestriction
