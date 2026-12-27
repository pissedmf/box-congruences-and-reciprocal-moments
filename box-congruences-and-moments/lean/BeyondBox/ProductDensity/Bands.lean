module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Projection measures, prefixes and dyadic bands
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Classical ComplexConjugate

namespace BeyondBox.ProductDensity

/-- The cylinder determined by the first `n` digits. Positions start at zero. -/
def cyl {D : Type*} (n : ℕ) (w : Fin n → D) : Set (ℕ → D) :=
  {d | ∀ i : Fin n, d i = w i}

/-- The min-entropy hypothesis, with the empty cylinder included. -/
def Prefix {D : Type*} [MeasurableSpace D] (ν : Measure (ℕ → D)) (C h : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → D), ν.real (cyl n w) ≤ C * Real.exp (-h * (n : ℝ))

/-- The product of the first `n` multipliers, starting from one. -/
def path (Y : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, Y i

def weight (diff : Bool) (P : ℕ → ℝ) (n : ℕ) : ℝ :=
  if diff then P n - P (n + 1) else P n

def project {D : Type*} (val : D ↪ ℝ) (diff : Bool) (P : ℕ → ℝ) (d : ℕ → D) : ℝ :=
  ∑' n, val (d n) * weight diff P n

def law {D : Type*} [MeasurableSpace D] (val : D ↪ ℝ) (ν : Measure (ℕ → D))
    (diff : Bool) (P : ℕ → ℝ) : Measure ℝ :=
  ν.map (project val diff P)

/-- The positive and negative halves of one band. -/
def freq (R : ℝ) : Set ℝ := {t | R ≤ |t| ∧ |t| ≤ 2 * R}

def wave (x : ℝ) : ℂ := (Real.fourierChar x : ℂ)

def hat (μ : Measure ℝ) (t : ℝ) : ℂ := ∫ y, wave (-(y * t)) ∂μ

def band (μ : Measure ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ∫ t in freq (2 ^ n), wave (x * t) * hat μ t

theorem freq_subset (R : ℝ) : freq R ⊆ Icc (-(2 * R)) (2 * R) :=
  fun _ ht ↦ abs_le.mp ht.2

theorem compact_freq (R : ℝ) : IsCompact (freq R) := by
  apply isCompact_Icc.of_isClosed_subset _ (freq_subset R)
  exact (isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)

theorem measurableSet_freq (R : ℝ) : MeasurableSet (freq R) :=
  (compact_freq R).measurableSet

instance finite_freq (R : ℝ) : IsFiniteMeasure (volume.restrict (freq R)) :=
  isFiniteMeasure_restrict.mpr (compact_freq R).measure_lt_top.ne

theorem volume_freq_le {R : ℝ} (hR : 0 ≤ R) : volume.real (freq R) ≤ 4 * R := by
  refine (measureReal_mono (μ := volume) (freq_subset R) isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  linarith

@[fun_prop] theorem continuous_wave : Continuous wave :=
  continuous_subtypeVal.comp Real.continuous_fourierChar

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Circle.norm_coe _

theorem wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  rw [wave, wave, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  rw [wave, wave, wave, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem hat_neg (μ : Measure ℝ) (t : ℝ) : hat μ (-t) = conj (hat μ t) := by
  simp only [hat, ← integral_conj, mul_neg, wave_neg]

@[fun_prop] theorem continuous_hat (μ : Measure ℝ) [IsFiniteMeasure μ] : Continuous (hat μ) := by
  unfold hat
  refine continuous_of_dominated (bound := fun _ ↦ 1) (fun _ ↦ ?_) (fun _ ↦ ?_)
    (integrable_const _) (ae_of_all _ fun _ ↦ ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun _ ↦ (norm_wave _).le
  · fun_prop

theorem norm_hat_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) : ‖hat μ t‖ ≤ 1 := by
  unfold hat
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y ↦ wave (-(y * t))) (C := 1) (ae_of_all _ fun _ ↦ (norm_wave _).le)

theorem band_im (μ : Measure ℝ) (n : ℕ) (x : ℝ) : (band μ n x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, band, ← integral_indicator (measurableSet_freq _),
    ← integral_conj]
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  rw [← MeasurePreserving.integral_comp e.measurePreserving e.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  refine ae_of_all _ fun t ↦ ?_
  by_cases h : 2 ^ n ≤ |t| ∧ |t| ≤ 2 * 2 ^ n
  · simp [e, indicator, freq, mul_neg, wave_neg, hat_neg, h]
  · simp [e, indicator, freq, h]

end BeyondBox.ProductDensity
