module

public import BeyondBox.DivisorProfile.LocalLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Identification of the limiting continuous density
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped Classical

namespace BeyondBox.DivisorProfile

section

theorem good_of_summable {G : ℝ → ℂ} (hs : Summable (fun j => bandNorm j G))
    {ε : ℝ} (hε : 0 < ε) : ∃ k, Good k ε G := by
  let S (n : ℕ) := ∑ j ∈ range n, bandNorm j G
  have h : Tendsto S atTop (𝓝 (∑' j, bandNorm j G)) := hs.hasSum.tendsto_sum_nat
  obtain ⟨k,hk⟩ := (h.eventually
    (lt_mem_nhds (sub_lt_self (∑' j, bandNorm j G) hε))).exists
  refine ⟨k, fun m => ?_⟩
  rcases le_total k m with hkm|hmk
  · rw [sum_Ico_eq_sub _ hkm]
    have hm : S m ≤ ∑' j, bandNorm j G :=
      hs.sum_le_tsum _ (fun j _ => bandNorm_nonneg j G)
    change S m - S k ≤ ε
    linarith
  · simpa [Ico_eq_empty_of_le hmk] using hε.le

theorem smooth_converges (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : Summable (fun j => bandNorm j (transform ν))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ x, |smooth ν (scale 2 X) x - profile (transform ν) x| ≤ ε := by
  have h : 0 < ε/5 := by positivity
  obtain ⟨k,hk⟩ := good_of_summable hs h
  obtain ⟨q,hq⟩ := cutoff_error (show (2:ℝ) < 3 by norm_num)
  have hc := (scale_zero (show (0:ℝ) < 2 by norm_num)).const_mul (cutSlope k)
  rw [mul_zero] at hc
  filter_upwards [eventually_gt_atTop (1:ℝ), (stopBand_atTop (show (0:ℝ) < 3 by norm_num)).eventually
    (eventually_ge_atTop k), hq.eventually (gt_mem_nhds h), hc.eventually (gt_mem_nhds h)]
    with X hX hkX hqX hcX x
  have hl := scale_pos 2 hX
  have hy : |x-x| ≤ 0 + scale 2 X := by simp [hl.le]
  have h₁ := uniform_local_compare ν (continuous_transform ν) (norm_transform_le ν) hkX hl
    (hk _) hk (d := 0) (fun _ _ => by simp) (Real.rpow_pos_of_pos (Real.log_pos hX) 3)
    (lt_stopBand_pow 3 X).le q hy
  rw [zero_add, mul_zero, add_zero] at h₁
  linarith

theorem tendsto_smooth (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : Summable (fun j => bandNorm j (transform ν))) (x : ℝ) :
    Tendsto (fun X => smooth ν (scale 2 X) x) atTop (𝓝 (profile (transform ν) x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [smooth_converges ν hs (half_pos hε)] with X hX
  rw [Real.dist_eq]
  exact (hX x).trans_lt (half_lt_self hε)

theorem moving_smooth_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : Summable (fun j => bandNorm j (transform ν))) {a b : ℝ} (hab : a < b)
    {u v : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun X => ∫ x in Set.Icc (u X) (v X), smooth ν (scale 2 X) x)
      atTop (𝓝 (∫ x in Set.Ioc a b, profile (transform ν) x)) := by
  let f := profile (transform ν)
  have hf : Continuous f := continuous_profile (continuous_transform ν) hs
  let F (y : ℝ) := ∫ t in (0:ℝ)..y, f t
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (fun a b => hf.intervalIntegrable a b) _
  have hF' {x y : ℝ} (hxy : x ≤ y) : F y - F x = ∫ t in Set.Ioc x y, f t := by
    rw [← intervalIntegral.integral_of_le hxy]
    exact intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)
  have hlim := (hF.continuousAt.tendsto.comp hv).sub (hF.continuousAt.tendsto.comp hu)
  rw [hF' hab.le] at hlim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < b-a+1 := by linarith
  let d := ε/2/(b-a+1)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [smooth_converges ν hs hd, Metric.tendsto_nhds.mp hlim _ (half_pos hε),
    (hv.sub hu).eventually (lt_mem_nhds (sub_pos.mpr hab)),
    (hv.sub hu).eventually (gt_mem_nhds (show b-a < b-a+1 by linarith)),
    eventually_gt_atTop (1:ℝ)] with X hx hF₀ huv hlen hX
  have hmid : dist (∫ x in Set.Icc (u X) (v X), smooth ν (scale 2 X) x)
      (F (v X) - F (u X)) ≤ ε/2 := by
    rw [hF' (sub_pos.mp huv).le, ← integral_Icc_eq_integral_Ioc, dist_eq_norm,
      ← integral_sub (smooth_integrable ν (scale_pos _ hX)).integrableOn hf.integrableOn_Icc]
    refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      (C := d) (fun x _ => by rw [Real.norm_eq_abs]; exact hx x)).trans ?_
    rw [Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr (sub_pos.mp huv).le)]
    exact (mul_le_mul_of_nonneg_left hlen.le hd.le).trans (div_mul_cancel₀ _ hp.ne').le
  exact lt_of_le_of_lt (dist_triangle _ (F (v X) - F (u X)) _)
    ((add_lt_add_of_le_of_lt hmid hF₀).trans_eq (add_halves _))

/-- The density is characterized by its mass on every half-open interval. -/
structure ContinuousDensity (ν : Measure ℝ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  mass : ∀ a b, ν.real (Set.Ioc a b) = ∫ x in Set.Ioc a b, f x

theorem profile_density (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : Summable (fun j => bandNorm j (transform ν))) :
    ContinuousDensity ν (profile (transform ν)) := by
  refine ⟨continuous_profile (continuous_transform ν) hs, ?_, ?_⟩
  · intro x
    refine ge_of_tendsto (tendsto_smooth ν hs x) ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
    exact smooth_nonneg (scale_pos _ hX) x
  · intro a b
    rcases lt_or_ge a b with hab|hab
    · have hz := scale_zero (show (0:ℝ) < 2 by norm_num)
      have hp (x : ℝ) : Tendsto (fun X => x + scale 2 X) atTop (𝓝 x) := by
        simpa using hz.const_add x
      have hm (x : ℝ) : Tendsto (fun X => x - scale 2 X) atTop (𝓝 x) := by
        simpa using hz.const_sub x
      apply le_antisymm
      · refine ge_of_tendsto (moving_smooth_integral ν hs hab (hm a) (hp b)) ?_
        filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
        exact (measureReal_mono Set.Ioc_subset_Icc_self).trans
          (mass_upper (scale_pos _ hX) a b)
      · refine le_of_tendsto (moving_smooth_integral ν hs hab (hp a) (hm b)) ?_
        filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
        exact (mass_lower (scale_pos _ hX) a b).trans
          (measureReal_mono Set.Ioo_subset_Ioc_self)
    · simp [Set.Ioc_eq_empty_of_le hab]

theorem density_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {r : ℕ} {b : ℝ} {ν : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (ν ω)]
    (hb : 0 < b) (ht : BandTail μ n r b)
    (ha : LowAgreement μ n r (fun ω => transform (ν ω))) :
    ∀ᵐ ω ∂μ, ContinuousDensity (ν ω) (profile (transform (ν ω))) := by
  filter_upwards [summable_ae hb ht ha (fun ω => continuous_transform (ν ω))] with ω hω
  exact profile_density _ hω

end

/-! ## Support, normalization and positivity of the profile supremum -/

section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {B : ℝ}

theorem profile_zero (hs : Summable (fun j => bandNorm j (transform ν)))
    (hb : ∀ᵐ y ∂ν, |y| ≤ B) {x : ℝ} (hx : B < |x|) :
    profile (transform ν) x = 0 := by
  have hz := scale_zero (show (0:ℝ) < 2 by norm_num)
  refine tendsto_nhds_unique (tendsto_smooth ν hs x) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hz.eventually (gt_mem_nhds (sub_pos.mpr hx))] with X hX hsX
  symm
  unfold smooth
  apply integral_eq_zero_of_ae
  filter_upwards [hb] with y hy
  apply scaled_zero (scale_pos _ hX)
  linarith [abs_sub_abs_le_abs_sub x y]

theorem profile_integral (hs : Summable (fun j => bandNorm j (transform ν)))
    (hb : ∀ᵐ y ∂ν, |y| ≤ B) : ∫ x, profile (transform ν) x = 1 := by
  have h : Set.Ioc (-B-1) B =ᵐ[ν] Set.univ := by
    filter_upwards [hb] with x hx
    have h' : x ∈ Set.Ioc (-B-1) B := ⟨by linarith [(abs_le.mp hx).1], (abs_le.mp hx).2⟩
    exact iff_of_true h' trivial
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-B-1) B)
    (f := profile (transform ν)) ?_, ← (profile_density ν hs).mass,
    measureReal_congr h, probReal_univ]
  intro x hx
  apply profile_zero hs hb
  exact lt_of_not_ge fun ht => hx ⟨by linarith [(abs_le.mp ht).1], (abs_le.mp ht).2⟩

def peak (f : ℝ → ℝ) := ⨆ x, f x

theorem profile_bdd {F : ℝ → ℂ} (hF : Continuous F) (hu : ∀ t, ‖F t‖ ≤ 1)
    (hs : Summable (fun j => bandNorm j F)) :
    BddAbove (Set.range (profile F)) := by
  obtain ⟨k,hk⟩ := good_of_summable hs (show (0:ℝ) < 1 by norm_num)
  refine ⟨1 + 2 * 2^k, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact (le_abs_self _).trans (hk.profile_le hF hu _)

theorem peak_pos (hs : Summable (fun j => bandNorm j (transform ν)))
    (hb : ∀ᵐ y ∂ν, |y| ≤ B) : 0 < peak (profile (transform ν)) := by
  by_contra! hh
  have hz : profile (transform ν) = fun _ => 0 := by
    funext x
    refine le_antisymm ?_ ((profile_density ν hs).nonneg x)
    exact (le_ciSup (profile_bdd (continuous_transform ν) (norm_transform_le ν) hs) x).trans hh
  have hi := profile_integral hs hb
  simp [hz] at hi

end

end BeyondBox.DivisorProfile
