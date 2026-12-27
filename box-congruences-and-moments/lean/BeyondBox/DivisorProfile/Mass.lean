module

public import BeyondBox.DivisorProfile.Smoothing

/-!
# Bracketing interval mass by smooth integrals
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

section

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {l : ℝ}

theorem shift_integral (hl : 0 < l) (y : ℝ) : ∫ x, scaled l (x-y) = 1 := by
  rw [integral_sub_right_eq_self, scaled_integral hl]

theorem shift_integral_le (hl : 0 < l) (y : ℝ) (A : Set ℝ) :
    ∫ x in A, scaled l (x-y) ≤ 1 :=
  (setIntegral_le_integral ((scaled_integrable hl).comp_sub_right y)
    (Eventually.of_forall fun _ => scaled_nonneg hl _)).trans (shift_integral hl y).le

theorem shift_nonneg (hl : 0 < l) (y : ℝ) (A : Set ℝ) :
    0 ≤ ∫ x in A, scaled l (x-y) :=
  integral_nonneg fun _ => scaled_nonneg hl _

theorem shift_prod_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (hl : 0 < l) :
    Integrable (fun p : ℝ × ℝ => scaled l (p.2-p.1)) (ν.prod volume) := by
  apply (integrable_prod_iff
    (show Continuous (fun p : ℝ × ℝ => scaled l (p.2-p.1)) by fun_prop).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun y => (scaled_integrable hl).comp_sub_right y, ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (scaled_nonneg hl _), shift_integral hl]
  exact integrable_const _

theorem smooth_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (hl : 0 < l) :
    Integrable (smooth ν l) :=
  (shift_prod_integrable ν hl).integral_prod_right

omit [IsFiniteMeasure ν] in
theorem smooth_nonneg (hl : 0 < l) (x : ℝ) : 0 ≤ smooth ν l x :=
  integral_nonneg fun _ => scaled_nonneg hl _

theorem mass_integral (ν : Measure ℝ) [IsFiniteMeasure ν] (hl : 0 < l) (A : Set ℝ) :
    ∫ x in A, smooth ν l x = ∫ y, ∫ x in A, scaled l (x-y) ∂volume ∂ν := by
  symm
  exact integral_integral_swap
    ((shift_prod_integrable ν hl).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

theorem mass_upper (hl : 0 < l) (a b : ℝ) :
    ν.real (Set.Icc a b) ≤ ∫ x in Set.Icc (a-l) (b+l), smooth ν l x := by
  let A := Set.Icc (a-l) (b+l)
  rw [mass_integral ν hl]
  have hi := (shift_prod_integrable ν hl).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  have hj : Integrable (fun y => ∫ x in A, scaled l (x-y)) ν := hi.integral_prod_left
  have h : ∫ y in Set.Icc a b, (∫ x in A, scaled l (x-y)) ∂ν = ν.real (Set.Icc a b) := by
    calc
      _ = ∫ _ in Set.Icc a b, (1:ℝ) ∂ν := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy
        rw [← shift_integral hl y]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        exact scaled_zero hl (le_of_not_gt fun h' => hx
          ⟨by linarith [(abs_lt.mp h').1, hy.1], by linarith [(abs_lt.mp h').2, hy.2]⟩)
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← h]
  exact setIntegral_le_integral hj (Eventually.of_forall fun _ => shift_nonneg hl _ _)

theorem mass_lower (hl : 0 < l) (a b : ℝ) :
    (∫ x in Set.Icc (a+l) (b-l), smooth ν l x) ≤ ν.real (Set.Ioo a b) := by
  let A := Set.Icc (a+l) (b-l)
  rw [mass_integral ν hl]
  have hi := (shift_prod_integrable ν hl).mono_measure
    (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  have hj : Integrable (fun y => ∫ x in A, scaled l (x-y)) ν := hi.integral_prod_left
  have h : ∫ y in Set.Ioo a b, (∫ x in A, scaled l (x-y)) ∂ν =
      ∫ y, (∫ x in A, scaled l (x-y)) ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    calc
      _ = ∫ _ in A, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        exact scaled_zero hl (le_of_not_gt fun h' => hy
          ⟨by linarith [(abs_lt.mp h').2, hx.1], by linarith [(abs_lt.mp h').1, hx.2]⟩)
      _ = _ := by simp
  change (∫ y, (∫ x in A, scaled l (x-y)) ∂ν) ≤ _
  rw [← h]
  have hi₁ : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioo a b) ν := (integrable_const _).integrableOn
  refine (setIntegral_mono_on hj.integrableOn hi₁ measurableSet_Ioo
    (fun y _ => shift_integral_le hl y A)).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

end

/-! ## Deterministic shrinking-window inequalities -/

section

variable {ν : Measure ℝ} [IsFiniteMeasure ν] {x l w B E c : ℝ}

theorem window_bounds (hl : 0 < l) (hw : 2*l ≤ w) {s : Set ℝ}
    (h₁ : Set.Ioo x (x+w) ⊆ s) (h₂ : s ⊆ Set.Icc x (x+w))
    (he : ∀ y, |y-x| ≤ w+l → |smooth ν l y - c| ≤ E) :
    (c-E)*(w-2*l) ≤ ν.real s ∧ ν.real s ≤ (c+E)*(w+2*l) := by
  have hi := smooth_integrable ν hl
  constructor
  · refine le_trans ?_ ((mass_lower hl x (x+w)).trans (measureReal_mono h₁))
    have hs : IntegrableOn (fun _ => c-E) (Set.Icc (x+l) (x+w-l)) volume :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine le_trans ?_ (setIntegral_mono_on hs hi.integrableOn measurableSet_Icc ?_)
    · rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
      exact le_of_eq (by ring)
    · intro y hy
      have h := (abs_le.mp (he y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))).1
      linarith
  · refine (measureReal_mono h₂).trans ((mass_upper hl x (x+w)).trans ?_)
    have hs : IntegrableOn (fun _ => c+E) (Set.Icc (x-l) (x+w+l)) volume :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    refine (setIntegral_mono_on hi.integrableOn hs measurableSet_Icc ?_).trans ?_
    · intro y hy
      have h := (abs_le.mp (he y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩))).2
      linarith
    · rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
      exact le_of_eq (by ring)

theorem window_estimate (hl : 0 < l) (hw : 2*l ≤ w) {s : Set ℝ}
    (h₁ : Set.Ioo x (x+w) ⊆ s) (h₂ : s ⊆ Set.Icc x (x+w))
    (hb : |c| ≤ B) (hE : 0 ≤ E)
    (he : ∀ y, |y-x| ≤ w+l → |smooth ν l y - c| ≤ E) :
    |ν.real s / w - c| ≤ 2*E + 2*(l/w)*B := by
  obtain ⟨hu, hv⟩ := window_bounds hl hw h₁ h₂ he
  have hw' : 0 < w := by linarith
  have hB := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hb) hl.le
  have hE' := mul_le_mul_of_nonneg_left hw hE
  have hE'' := mul_nonneg hE hl.le
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hw']
    field_simp
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hw']
    field_simp
    nlinarith

end

end BeyondBox.DivisorProfile
