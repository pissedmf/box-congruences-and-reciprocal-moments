module
public import BeyondBox.TwistDirections.Moments

public import Mathlib.MeasureTheory.Integral.Regular
public import Mathlib.Topology.UrysohnsLemma

/-!
# Transferring exponential moments to compactly supported tests
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology

variable {V : Type*} [MeasurableSpace V] {μ : ℝ → Measure V} {ν : Measure V}

private theorem int_dist {f g w : V → ℝ} (hf : Integrable f ν)
    (hg : Integrable g ν) (hw : Integrable w ν) (δ : ℝ)
    (h : ∀ᵐ x ∂ν, |g x - f x| ≤ δ * w x) :
    |(∫ x, g x ∂ν) - ∫ x, f x ∂ν| ≤ δ * ∫ x, w x ∂ν := by
  rw [← integral_sub hg hf, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hg.sub hf).abs (hw.const_mul δ) h)

/-- A weighted approximation lemma with no finiteness requirement on the total masses. -/
theorem Tests.of_approx {w f : V → ℝ} (hw : Tests μ ν w)
    (hf : Integrable f ν) (hμf : ∀ᶠ X in atTop, Integrable f (μ X))
    (hap : ∀ δ : ℝ, 0 < δ → ∃ g, Tests μ ν g ∧
      (∀ᵐ x ∂ν, |g x - f x| ≤ δ * w x) ∧
      ∀ᶠ X in atTop, ∀ᵐ x ∂μ X, |g x - f x| ≤ δ * w x) : Tests μ ν f := by
  refine ⟨hf, hμf, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let B := |∫ x, w x ∂ν| + 1
  have hB : 0 < B := by unfold B; positivity
  have hlt : (∫ x, w x ∂ν) < B := lt_add_of_le_of_pos (le_abs_self _) zero_lt_one
  let δ := (ε / 4) / B
  have hd : 0 < δ := div_pos (by positivity) hB
  have he : δ * B = ε/4 := div_mul_cancel₀ _ hB.ne'
  obtain ⟨g,hg,hν,hμ⟩ := hap δ hd
  have hn := (int_dist hf hg.target hw.target δ hν).trans
    (mul_le_mul_of_nonneg_left hlt.le hd.le)
  filter_upwards [hμf, hw.source, hg.source, hμ, hw.limit.eventually (gt_mem_nhds hlt),
    (Metric.tendsto_nhds.mp hg.limit) (ε/4) (by positivity)] with X hfX hwX hgX hx hX heX
  have hm := (int_dist hfX hgX hwX δ hx).trans
    (mul_le_mul_of_nonneg_left hX.le hd.le)
  rw [Real.dist_eq, abs_lt] at heX ⊢
  constructor <;> linarith [(abs_le.mp hn).1, (abs_le.mp hn).2,
    (abs_le.mp hm).1, (abs_le.mp hm).2]

variable {n : ℕ}

/-- Truncated negative logarithms provide a continuous extension to the whole cube. -/
private theorem undo_weight {f : (Fin n → ℝ) → ℝ}
    (h : Continuous f) (hs : HasCompactSupport f) :
    ∃ g : C(Fin n → ℝ, ℝ), ∀ x, f x = g (expCoord x) * moment 0 x := by
  obtain ⟨B,hB⟩ := (show IsCompact (tsupport f) from hs).isBounded.subset_ball 0
  let L (y : Fin n → ℝ) (i : Fin n) := -Real.log (max (Real.exp (-B)) (y i))
  have hc : Continuous L := by
    apply continuous_pi
    intro i
    apply Continuous.neg
    exact (continuous_const.max (continuous_apply _)).log fun y =>
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)).ne'
  have hm : Continuous (moment (n := n) 0) := by unfold moment; fun_prop
  refine ⟨⟨fun y => f (L y) / moment 0 (L y), (h.comp hc).div (hm.comp hc)
    (fun y => (moment_pos _ _).ne')⟩, fun x => ?_⟩
  change f x = f (L (expCoord x)) / moment 0 (L (expCoord x)) * moment 0 x
  by_cases hx : ∀ i, x i ≤ B
  · have he : L (expCoord x) = x := by
      ext i
      simp [L, expCoord, max_eq_right (Real.exp_le_exp.mpr (neg_le_neg (hx i)))]
    rw [he, div_mul_cancel₀ _ (moment_pos _ _).ne']
  · push Not at hx
    obtain ⟨i,hi⟩ := hx
    have hz : ∀ z : Fin n → ℝ, B ≤ z i → f z = 0 := by
      intro z hz
      by_contra hne
      have hnorm := hB (subset_tsupport f hne)
      rw [Metric.mem_ball, dist_zero_right] at hnorm
      exact hnorm.not_ge ((hz.trans (le_abs_self _)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i))
    rw [hz x hi.le, hz (L (expCoord x)) (by
      simp [L, expCoord, max_eq_left (Real.exp_le_exp.mpr (neg_le_neg hi.le))])]
    simp

variable {ρ : ℝ → Measure (Fin n → ℝ)} {σ : Measure (Fin n → ℝ)}

theorem compact_tests [IsFiniteMeasureOnCompacts σ]
    (hρ : ∀ᶠ X in atTop, ∀ᵐ t ∂ρ X, t ∈ orthant n)
    (hσ : ∀ᵐ t ∂σ, t ∈ orthant n)
    (h : ∀ k, Tests ρ σ (moment k)) {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hs : HasCompactSupport f) : Tests ρ σ f := by
  obtain ⟨g,hg⟩ := undo_weight hf hs
  have hc : ∀ x ∈ orthant n, expCoord x ∈ Set.Icc 0 1 := fun x hx =>
    ⟨fun i => (Real.exp_pos _).le, fun i => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hx i))⟩
  have hi : ∀ᶠ X in atTop, Integrable f (ρ X) := by
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := 1)).exists_bound_of_continuousOn
      g.continuous.continuousOn
    filter_upwards [(h 0).source, hρ] with X hX hX'
    refine (hX.const_mul B).mono' hf.aestronglyMeasurable ?_
    filter_upwards [hX'] with x hx
    rw [hg x, norm_mul, Real.norm_eq_abs (moment 0 x), abs_of_pos (moment_pos 0 x)]
    exact mul_le_mul_of_nonneg_right (hB _ (hc x hx)) (moment_pos _ _).le
  apply (h 0).of_approx (hf.integrable_of_hasCompactSupport hs) hi
  intro δ hδ
  obtain ⟨p,hp,hpg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (generated_separates n) g (isCompact_Icc (a := 0) (b := 1)) hδ
  have hb : ∀ x ∈ orthant n, |p (expCoord x) * moment 0 x - f x| ≤ δ * moment 0 x := by
    intro x hx
    have hx' := hc x hx
    rw [hg x, ← sub_mul, abs_mul, abs_of_pos (moment_pos 0 x)]
    apply mul_le_mul_of_nonneg_right _ (moment_pos _ _).le
    simpa only [Real.norm_eq_abs] using (hpg _ hx').le
  exact ⟨_, polynomial_tests h hp, hσ.mono hb, hρ.mono fun _ hm => hm.mono hb⟩

end BeyondBox.TwistDirections

/-!
# From compactly supported test functions to Jordan regions
-/

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped ENNReal Topology

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V]
  [LocallyCompactSpace V] [RegularSpace V]
  {μ : ℝ → Measure V} {ν : Measure V} [IsFiniteMeasureOnCompacts ν]
  [Measure.InnerRegularCompactLTTop ν] {D : Set V}

/-- A portmanteau argument for possibly infinite measures. -/
theorem tendsto_jordan
    (ht : ∀ f : V → ℝ, Continuous f → HasCompactSupport f →
      (∀ᶠ X in atTop, Integrable f (μ X)) ∧
      Tendsto (fun X => ∫ x, f x ∂μ X) atTop (𝓝 (∫ x, f x ∂ν)))
    (hD : IsCompact D) (hbd : ν (frontier D) = 0) :
    Tendsto (fun X => μ X D) atTop (𝓝 (ν D)) := by
  have hI : ν (interior D) = ν D :=
    measure_congr (interior_ae_eq_of_null_frontier hbd)
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [← hI] at hr
    have hfin : ν (interior D) ≠ ∞ := measure_ne_top_of_subset interior_subset hD.measure_lt_top.ne
    obtain ⟨K, hKD, hK, hrK⟩ :=
      isOpen_interior.measurableSet.exists_lt_isCompact_of_ne_top hfin hr
    obtain ⟨f, hfK, hfD, hfs, hf⟩ := exists_continuous_one_zero_of_isCompact hK
      isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKD)
    have hl : r < ENNReal.ofReal (∫ x, f x ∂ν) := by
      apply hrK.trans_le
      apply (f.continuous.integrable_of_hasCompactSupport hfs).measure_le_integral
      · exact Eventually.of_forall fun x => (hf x).1
      · intro x hx
        exact (hfK hx).ge
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht f f.continuous hfs).2
    filter_upwards [hc.eventually (lt_mem_nhds hl)] with X hX
    exact lt_of_lt_of_le hX (integral_le_measure (fun x _ => (hf x).2)
      (fun x hx => (hfD (fun h => hx (interior_subset h))).le))
  · obtain ⟨U, hDU, hU, hrU⟩ := hD.exists_isOpen_lt_of_lt r hr
    obtain ⟨f, hfD, hfU, hfs, hf⟩ := exists_continuous_one_zero_of_isCompact hD
      hU.isClosed_compl (disjoint_compl_right_iff_subset.mpr hDU)
    have hl : ENNReal.ofReal (∫ x, f x ∂ν) < r :=
      (integral_le_measure (fun x _ => (hf x).2) (fun x hx => (hfU hx).le)).trans_lt hrU
    obtain ⟨hi, ht'⟩ := ht f f.continuous hfs
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht'
    filter_upwards [hi, hc.eventually (gt_mem_nhds hl)] with X hX hX'
    apply lt_of_le_of_lt _ hX'
    exact hX.measure_le_integral (Eventually.of_forall fun x => (hf x).1)
      (fun x hx => (hfD hx).ge)

end BeyondBox.TwistDirections
