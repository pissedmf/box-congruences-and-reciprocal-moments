module

public import BeyondBox.SymmetricCover.RealCharts
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The archimedean constant in terms of Euler integrals
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

def realValue :=
  (31 : ℝ) ^ (-hExp) * eulerIntegral (1 / 2) hExp hExp (1 / cut) +
    midScale * (eulerIntegral kExp hExp (1 / 2) (1 - 1 / cut) +
      eulerIntegral (1 / 2) kExp kExp (1 / cut))

theorem mid_image : midMap '' Ioo 0 1 = Ioo 1 cut := by
  ext t
  constructor
  · rintro ⟨u, ⟨h₁, h₂⟩, rfl⟩
    unfold midMap cut
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    refine ⟨(cut - t) / (cut - 1), ?_, ?_⟩
    · have hp : 0 < cut - 1 := by norm_num [cut]
      exact ⟨div_pos (sub_pos.mpr h₂) hp, (div_lt_one hp).mpr (by linarith)⟩
    · unfold midMap cut
      ring

theorem last_image : lastMap '' Ioo 0 1 = Ioi cut := by
  have hb : 0 < cut := by norm_num [cut]
  ext t
  constructor
  · rintro ⟨u, ⟨h₁, h₂⟩, rfl⟩
    exact (lt_div_iff₀ h₁).mpr (mul_lt_of_lt_one_right hb h₂)
  · intro ht
    have ht' : cut < t := ht
    have hp := hb.trans ht'
    refine ⟨cut / t, ⟨div_pos hb hp, (div_lt_one hp).mpr ht'⟩, ?_⟩
    unfold lastMap
    field_simp

private theorem chart_mass {a b d z A : ℝ} {f f' : ℝ → ℝ} (ha : 0 < a)
    (hb : 0 < b) (hz : z ∈ Ico (0 : ℝ) 1) (hA : 0 < A)
    (hf' : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' u) (Ioo 0 1) u)
    (hi : InjOn f (Ioo 0 1))
    (hw : ∀ u ∈ Ioo (0 : ℝ) 1, |f' u| * squareWeight (f u) = A * eulerWeight a b d z u) :
    (∫⁻ t in f '' Ioo (0 : ℝ) 1, squareMass t) = ENNReal.ofReal (A * eulerIntegral a b d z) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hf' hi,
    ENNReal.ofReal_mul hA.le, ← (euler_evaluation ha hb d hz).2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [squareMass, ← ENNReal.ofReal_mul (abs_nonneg _), hw u hu, ENNReal.ofReal_mul hA.le]

theorem area_euler : volume region = ENNReal.ofReal realValue ∧ 0 < realValue := by
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hb : 0 < hExp := by norm_num [hExp]
  have hc : 0 < kExp := by norm_num [kExp]
  have hz : 1 / cut ∈ Ico (0 : ℝ) 1 := by norm_num [cut]
  have hz' : 1 - 1 / cut ∈ Ico (0 : ℝ) 1 := by norm_num [cut]
  have hs : 0 < midScale := by unfold midScale cut; positivity
  have h₁ := chart_mass (f := id) (f' := fun _ => 1) (d := hExp) ha hb hz
    (show (0 : ℝ) < 31 ^ (-hExp) by positivity)
    (fun u _ => (hasDerivAt_id u).hasDerivWithinAt) (fun _ _ _ _ e => e)
    (fun _ hu => by simpa only [abs_one, one_mul, id_eq] using first_weight hu)
  rw [image_id] at h₁
  have h₂ := chart_mass (f := midMap) (f' := fun _ => -(cut - 1)) (d := 1 / 2)
    hc hb hz' hs (by
      intro u _
      unfold midMap
      simpa using! (((hasDerivAt_id' u).const_mul (cut - 1)).const_sub cut).hasDerivWithinAt
        (s := Ioo 0 1)) (by
      intro u _ v _ he
      unfold midMap cut at he
      linarith) (fun _ hu => middle_weight hu)
  rw [mid_image] at h₂
  have h₃ := chart_mass (f := lastMap) (f' := fun u => -(cut / u ^ 2)) (d := kExp) ha hc hz hs
    (by
      intro u hu
      unfold lastMap
      simpa [neg_div] using! ((hasDerivAt_const u cut).fun_div
        (hasDerivAt_id' u) hu.1.ne').hasDerivWithinAt (s := Ioo 0 1))
    (by
      intro u hu v hv he
      have h := (div_eq_div_iff hu.1.ne' hv.1.ne').mp he
      exact mul_left_cancel₀ (show cut ≠ 0 by norm_num [cut]) h.symm)
    (fun _ hu => last_weight hu)
  rw [last_image] at h₃
  have hp := (euler_evaluation ha hb hExp hz).1
  have hq := (euler_evaluation hc hb (1 / 2) hz').1
  have hr := (euler_evaluation ha hc kExp hz).1
  unfold realValue
  rw [mul_add]
  refine ⟨?_, by positivity⟩
  rw [square_integral, split_mass (show (0 : ℝ) ≤ 1 from zero_le_one), split_mass (by norm_num [cut] : 1 ≤ cut),
    h₁, h₂, h₃, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

theorem real_formula :
    Integrable integrand ∧ (∫ t : ℝ, integrand t) = realValue ∧
      (volume region).toReal = realValue := by
  obtain ⟨he, hp⟩ := area_euler
  have hv : (volume region).toReal = realValue := by rw [he, ENNReal.toReal_ofReal hp.le]
  have hm : Measurable integrand := by unfold integrand delta; fun_prop
  have hn : 0 ≤ᵐ[volume] integrand :=
    Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hi : Integrable integrand := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn, ← area_formula, he]
    exact ENNReal.ofReal_ne_top
  refine ⟨hi, ?_, hv⟩
  rw [area_formula, ← ofReal_integral_eq_lintegral_ofReal hi hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)] at hv
  exact hv

end BeyondBox.SymmetricCover
