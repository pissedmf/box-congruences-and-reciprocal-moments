module

public import BeyondBox.DivisorPoisson.Grid
public import BeyondBox.RandomOscillation.Expansion

/-!
# Frequency averaging for finite and countable random environments
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile MeasureTheory RandomOscillation

instance finite_bandSet (k : ℕ) : IsFiniteMeasure (volume.restrict (bandSet k)) :=
  isFiniteMeasure_restrict.mpr ((measure_mono (bandSet_sub k)).trans_lt
    isCompact_Icc.measure_lt_top).ne

theorem real_band (k : ℕ) {F : ℝ → ℂ} {A : ℝ} (hF : Shift A F) (x : ℝ) :
    (∫ t in bandSet k, phase (t*x) * F t).im = 0 := by
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have h : MeasurePreserving (fun t : ℝ => -t) (volume.restrict (bandSet k))
      (volume.restrict (bandSet k)) := by
    have he : e ⁻¹' (bandSet k) = bandSet k := by ext; simp [e,bandSet]
    have hh := e.measurePreserving.restrict_preimage (bandSet_meas k)
    rw [he] at hh
    exact hh
  apply band_im_eq_zero h
  intro t
  rw [neg_mul, phase_neg, hF.symm, map_mul]

abbrev bandProduct (k m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ => volume.restrict (bandSet k))

theorem bandProduct_ae (k m : ℕ) :
    ∀ᵐ ξ ∂bandProduct k m, ∀ i, ξ i ∈ bandSet k :=
  Filter.eventually_all.mpr fun _ =>
    Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem (bandSet_meas k))

theorem bandProduct_real_le (k : ℕ) {m : ℕ} {s : Set (Fin m → ℝ)} (hs : volume s ≠ ⊤) :
    (bandProduct k m).real s ≤ volume.real s := by
  unfold bandProduct
  rw [← Measure.restrict_pi_pi]
  exact ENNReal.toReal_mono hs (Measure.restrict_le_self _)

theorem measurable_countable_shift {Ω : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] {f : Ω → ℝ → ℂ} (h : ∀ ω, ∃ A, Shift A (f ω)) :
    Measurable (Function.uncurry f) := by
  apply measurable_from_prod_countable_right
  exact fun ω => (h ω).choose_spec.cont.measurable

theorem moment_of_shift {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : ℕ} (hm : Even m) {f : Ω → ℝ → ℂ} (h : ∀ ω, ∃ A, Shift A (f ω))
    (hmeas : Measurable (Function.uncurry f)) (k : ℕ) (x : ℝ) :
    (∫ ω, ‖band k (f ω) x‖ ^ m ∂μ) ≤
      ∫ ξ : Fin m → ℝ, G μ f ξ ∂bandProduct k m := by
  have hp : Measurable (fun t : ℝ => phase (t*x)) :=
    continuous_phase.measurable.comp (measurable_id.mul measurable_const)
  have hi := moment_le_integral_G (μ := μ) (ν := volume.restrict (bandSet k))
    hm hp (fun t => norm_phase _) hmeas (fun ω => (h ω).choose_spec.bounded)
    (fun ω => real_band k (h ω).choose_spec x)
  simpa only [band, mul_comm (phase _), bandProduct] using hi

end BeyondBox.DivisorPoisson
