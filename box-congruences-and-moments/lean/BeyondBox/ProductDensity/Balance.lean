module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stationary saturation at the critical drift
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace BeyondBox.ProductDensity

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω}

/-- A stationary difference dominated above by an integrable increment of
nonpositive mean actually equals that increment. The stationary observable
itself need not be integrable. -/
theorem stationary_saturation (hT : MeasurePreserving T μ μ)
    {f z : Ω → ℝ} (hf : Measurable f) (hz : Integrable z μ)
    (hmean : ∫ ω, z ω ∂μ ≤ 0)
    (hdom : ∀ᵐ ω ∂μ, f ω - f (T ω) ≤ z ω) :
    ∀ᵐ ω ∂μ, f ω - f (T ω) = z ω := by
  let cut (n : ℕ) (x : ℝ) := max (-(n : ℝ)) (min n x)
  let d (n : ℕ) (ω : Ω) := cut n (f ω) - cut n (f (T ω))
  let w (n : ℕ) (ω : Ω) := max (d n ω) (z ω - 1)
  let v (ω : Ω) := max (f ω - f (T ω)) (z ω - 1)
  have hcut (n : ℕ) : Measurable (cut n) := by unfold cut; fun_prop
  have hi (n : ℕ) : Integrable (fun ω ↦ cut n (f ω)) μ := by
    refine Integrable.of_bound ((hcut n).comp hf).aestronglyMeasurable n ?_
    refine ae_of_all _ fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (min_le_left _ _)⟩
  have hd (n : ℕ) : Integrable (d n) μ :=
    (hi n).sub (hT.integrable_comp_of_integrable (hi n))
  have hw (n : ℕ) : Integrable (w n) μ := (hd n).sup (hz.sub (integrable_const _))
  have he (n : ℕ) : 0 ≤ ∫ ω, w n ω ∂μ := by
    have h₀ : ∫ ω, d n ω ∂μ = 0 := by
      unfold d
      rw [integral_sub (hi n) (show Integrable (fun ω ↦ cut n (f (T ω))) μ from
        hT.integrable_comp_of_integrable (hi n))]
      rw [show (∫ ω, cut n (f (T ω)) ∂μ) = ∫ ω, cut n (f ω) ∂μ from
        (integral_map hT.measurable.aemeasurable
          (((hcut n).comp hf).aestronglyMeasurable (μ := μ.map T))).symm.trans
          (by simp only [hT.map_eq, Function.comp_apply])]
      exact sub_self _
    exact h₀.symm.le.trans (integral_mono (hd n) (hw n) (fun _ ↦ le_max_left _ _))
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖w n ω‖ ≤ |z ω| + 1 := by
    filter_upwards [hdom] with ω hω
    have hle : cut n (f ω) - cut n (f (T ω)) ≤ |z ω| := by
      unfold cut
      have := le_abs_self (z ω)
      have := abs_nonneg (z ω)
      grind
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by linarith [neg_le_abs (z ω)]) (le_max_right _ _),
      max_le (hle.trans (by linarith)) (by linarith [le_abs_self (z ω)])⟩
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ w n ω) atTop (𝓝 (v ω)) := by
    refine ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max |f ω| |f (T ω)|))] with n hn
    have h₁ := abs_le.mp ((le_max_left _ _).trans hn)
    have h₂ := abs_le.mp ((le_max_right _ _).trans hn)
    simp [w, d, cut, min_eq_right h₁.2, min_eq_right h₂.2, max_eq_right h₁.1,
      max_eq_right h₂.1, v]
  have hb : Integrable (fun ω ↦ |z ω| + 1) μ := hz.abs.add (integrable_const _)
  have htc := tendsto_integral_of_dominated_convergence (fun ω ↦ |z ω| + 1)
    (fun n ↦ (hw n).1) hb hbound ht
  have hv : Integrable v μ := by
    refine hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hw n).1) ht) ?_
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by linarith [neg_le_abs (z ω)]) (le_max_right _ _),
      max_le (by linarith [le_abs_self (z ω)]) (by linarith [le_abs_self (z ω)])⟩
  have hv₀ : 0 ≤ ∫ ω, v ω ∂μ := ge_of_tendsto' htc he
  have hle : v ≤ᵐ[μ] z :=
    hdom.mono fun _ h ↦ max_le h (sub_le_self _ zero_le_one)
  have heq := (integral_eq_iff_of_ae_le hv hz hle).mp
    ((integral_mono_ae hv hz hle).antisymm (hmean.trans hv₀))
  filter_upwards [heq] with ω h
  change max (f ω - f (T ω)) (z ω - 1) = z ω at h
  grind

/-- Equality in every capped stationarity relation forces the multiplier to be trivial. -/
private theorem zero_of_capped_eq {x y z : ℝ}
    (h : ∀ a : ℚ, min (a:ℝ) x - min (a:ℝ) y = if y < (a:ℝ) then z else 0) : z = 0 := by
  obtain ⟨b, hb₁, _⟩ := exists_rat_btwn (lt_add_one (max x y))
  have hx := (le_max_left _ _).trans_lt hb₁
  have hy := (le_max_right _ _).trans_lt hb₁
  have he : x - y = z := by
    simpa only [min_eq_right hx.le, min_eq_right hy.le, hy, ite_true] using h b
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn hxy
    have ha := h a
    rw [min_eq_right ha₁.le, min_eq_left ha₂.le, ite_eq_right ha₂.not_gt] at ha
    linarith
  · linarith
  · obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn hxy
    have ha := h a
    rw [min_eq_left ha₂.le, min_eq_right ha₁.le, ite_eq_left ha₁] at ha
    linarith

/-- A nonnegative stationary random variable cannot satisfy a multiplicative
upper recursion with independent future and nonpositive mean log increment.
This also covers the zero-drift case without any second-moment hypothesis. -/
theorem stationary_zero (hT : MeasurePreserving T μ μ)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Integrable Y μ)
    (hmean : ∫ ω, Y ω ∂μ ≤ 0) (hne : ∀ᵐ ω ∂μ, Y ω ≠ 0)
    (hind : IndepFun (X ∘ T) Y μ)
    (hdom : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ X ω ≤ Real.exp (Y ω) * X (T ω)) :
    ∀ᵐ ω ∂μ, X ω = 0 := by
  have hX' := hX.comp hT.measurable
  let S := {ω | 0 < X ω}
  have hs : MeasurableSet S := measurableSet_lt measurable_const hX
  have he : S =ᵐ[μ] T ⁻¹' S := by
    apply ae_eq_of_ae_subset_of_measure_ge _ (hT.measure_preimage hs.nullMeasurableSet).le
      hs.nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [hdom] with ω hω h
    exact pos_of_mul_pos_right (h.trans_le hω.2) (Real.exp_pos _).le
  have ht : ∀ a : ℚ, ∀ᵐ ω ∂μ,
      min (a:ℝ) (Real.log (X ω)) - min (a:ℝ) (Real.log (X (T ω))) =
      if 0 < X (T ω) ∧ Real.log (X (T ω)) < (a:ℝ) then Y ω else 0 := by
    intro a
    let f (x : ℝ) := if 0 < x ∧ Real.log x < (a:ℝ) then (1:ℝ) else 0
    have hf : Measurable f := Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt Real.measurable_log measurable_const)) measurable_const measurable_const
    have hfi : Integrable (fun ω ↦ f (X (T ω)) * Y ω) μ := by
      refine hY.norm.mono' (((hf.comp hX').aestronglyMeasurable).mul hY.1) ?_
      filter_upwards with ω
      unfold f
      split <;> simp
    have hfmean : ∫ ω, f (X (T ω)) * Y ω ∂μ ≤ 0 := by
      have h := hind.comp hf (measurable_id (α := ℝ))
      change ∫ ω, (f ∘ X ∘ T) ω * (id ∘ Y) ω ∂μ ≤ 0
      rw [h.integral_fun_mul_eq_mul_integral (hf.comp hX').aestronglyMeasurable hY.1]
      exact mul_nonpos_of_nonneg_of_nonpos (integral_nonneg fun ω ↦ by
        change 0 ≤ f (X (T ω))
        unfold f
        split <;> simp) hmean
    have hc := stationary_saturation (f := fun ω ↦ min (a:ℝ) (Real.log (X ω))) hT
      (measurable_const.min (Real.measurable_log.comp hX)) hfi hfmean (by
        filter_upwards [he, hdom, hT.quasiMeasurePreserving.ae hdom] with ω he' h₁ h₂
        change (0 < X ω) ↔ (0 < X (T ω)) at he'
        unfold f
        by_cases hpos : 0 < X ω
        · have hp : 0 < X (T ω) := he'.mp hpos
          have h := Real.log_le_log hpos h₁.2
          rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at h
          have hle : min (a:ℝ) (Real.log (X ω)) ≤ Real.log (X ω) := min_le_right _ _
          by_cases hl : Real.log (X (T ω)) < (a:ℝ)
          · rw [ite_eq_left ⟨hp,hl⟩, one_mul, min_eq_right hl.le]
            linarith
          · rw [ite_eq_right (fun h ↦ hl h.2), zero_mul, min_eq_left (le_of_not_gt hl)]
            exact sub_nonpos.mpr (min_le_left _ _)
        · have hp : ¬ 0 < X (T ω) := by rwa [← he']
          simp [h₁.1.antisymm' (le_of_not_gt hpos), h₂.1.antisymm' (le_of_not_gt hp)])
    filter_upwards [hc] with ω h
    simpa only [f, ite_mul, one_mul, zero_mul] using h
  filter_upwards [ae_all_iff.mpr ht, he, hne, hdom] with ω h he' h₀ h₁
  by_contra hpos
  have hp : 0 < X (T ω) := (show 0 < X ω ↔ 0 < X (T ω) from he').mp
    (lt_of_le_of_ne h₁.1 (Ne.symm hpos))
  apply h₀
  exact zero_of_capped_eq (x := Real.log (X ω)) (y := Real.log (X (T ω))) fun a ↦ by
    simpa only [hp, true_and] using h a

end BeyondBox.ProductDensity
