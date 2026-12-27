module

public import BeyondBox.DivisorProfile.Transfer
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

/-!
# Distributional perturbation and moving normal thresholds
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Topology
open scoped Classical

namespace BeyondBox.DivisorBoundary

open BeyondBox.DivisorProfile

def normalCDF : ℝ → ℝ := cdf (gaussianReal 0 1)

theorem normal_continuous : Continuous normalCDF := by
  let g := gaussianReal 0 1
  have hn : NullSingletonClass g := nullSingletonClass_gaussianReal one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro x
  change ContinuousAt (cdf g) x
  rw [(cdf g).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf g).rightLim_eq]
  have h := (cdf g).measure_singleton x
  rw [measure_cdf, measure_singleton] at h
  exact le_antisymm ((cdf g).mono.leftLim_le le_rfl)
    (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))

theorem normal_zero : normalCDF 0 = 1/2 := by
  let g := gaussianReal 0 1
  have hn : NullSingletonClass g := nullSingletonClass_gaussianReal one_ne_zero
  have hm : g.map (fun x => -x) = g := by
    unfold g
    rw [gaussianReal_map_neg, neg_zero]
  have he : g.real (Set.Iic 0) = g.real (Set.Ioi 0) := by
    calc
      _ = (g.map (fun x => -x)).real (Set.Iic 0) := by rw [hm]
      _ = g.real (Set.Ici 0) := by
        rw [map_measureReal_apply (show Measurable (fun x : ℝ => -x) by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp
      _ = _ := measureReal_congr Ioi_ae_eq_Ici.symm
  have h := measureReal_add_measureReal_compl (μ := g) (measurableSet_Iic (a := (0:ℝ)))
  rw [Set.compl_Iic, probReal_univ] at h
  change cdf g 0 = _
  rw [cdf_eq_real]
  linarith

def ell (X : ℝ) := Real.log (Real.log X)

theorem ell_atTop : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem sqrt_ell_atTop : Tendsto (fun X => Real.sqrt (ell X)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp ell_atTop

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z Y : ℝ → Ω → ℝ} {H : ℝ → ℝ}

theorem cdf_control {F : ℝ → ℝ → ℝ} {A : ℝ → ℝ} {a : ℝ}
    (h : ∀ x, Tendsto (F x) atTop (𝓝 (H x))) (hc : Continuous H)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ X in atTop, F (a-e) X - e ≤ A X ∧ A X ≤ F (a+e) X + e) :
    Tendsto A atTop (𝓝 (H a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := a)) _ hp
  let e := min (d/2) (ε/3)
  have he : 0 < e := lt_min (by positivity) hp
  have hed : e < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have heε : e ≤ ε/3 := min_le_right _ _
  have hm := hd' (x := a-e) (by
    rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos he]
    exact hed)
  have hp' := hd' (x := a+e) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos he]; exact hed)
  filter_upwards [hb e he, Metric.tendsto_nhds.mp (h (a-e)) _ hp,
    Metric.tendsto_nhds.mp (h (a+e)) _ hp] with X hX h₁ h₂
  simp only [Real.dist_eq, abs_lt] at hm hp' h₁ h₂ ⊢
  constructor <;> linarith [hX.1,hX.2]

omit [IsProbabilityMeasure μ] in
theorem cdf_squeeze {A : ℝ → Set Ω} {a : ℝ} (h : LawLimit μ Z H) (hc : Continuous H)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ X in atTop,
      μ.real {ω | Z X ω ≤ a-e} - e ≤ μ.real (A X) ∧
      μ.real (A X) ≤ μ.real {ω | Z X ω ≤ a+e} + e) :
    Tendsto (fun X => μ.real (A X)) atTop (𝓝 (H a)) := by
  exact cdf_control (F := fun x X => μ.real {ω | Z X ω ≤ x}) (fun x => h x hc.continuousAt) hc hb

theorem law_perturb (h : LawLimit μ Z H) (hc : Continuous H)
    (he : ∀ e : ℝ, 0 < e → ∀ᶠ X : ℝ in atTop,
      Risk μ e (fun ω => |Y X ω - Z X ω| ≤ e)) :
    LawLimit μ Y H := by
  intro a _
  apply cdf_squeeze h hc
  intro e he'
  filter_upwards [he e he'] with X hx
  constructor
  · rw [sub_le_iff_le_add]
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hx))
    intro ω hw
    apply or_iff_not_imp_right.mpr
    intro hw'
    have hl := (abs_le.mp (not_not.mp hw')).2
    change Z X ω ≤ a-e at hw
    change Y X ω ≤ a
    linarith
  · refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hx))
    intro ω hw
    apply or_iff_not_imp_right.mpr
    intro hw'
    have hl := (abs_le.mp (not_not.mp hw')).1
    change Y X ω ≤ a at hw
    change Z X ω ≤ a+e
    linarith

theorem law_moving (h : LawLimit μ Z H) (hc : Continuous H)
    {u : ℝ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun X => μ.real {ω | Z X ω < u X}) atTop (𝓝 (H a)) := by
  apply cdf_squeeze h hc
  intro e he
  filter_upwards [hu.eventually (lt_mem_nhds (sub_lt_self a he)),
    hu.eventually (gt_mem_nhds (lt_add_of_pos_right a he))] with X h₁ h₂
  exact ⟨(sub_le_self _ he.le).trans (measureReal_mono fun ω hw => lt_of_le_of_lt hw h₁),
    (measureReal_mono (fun ω hw => le_of_lt (lt_trans hw h₂))).trans (le_add_of_nonneg_right he.le)⟩

end BeyondBox.DivisorBoundary
