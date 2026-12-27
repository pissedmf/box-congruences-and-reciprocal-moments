module

public import BeyondBox.ProductDensity.Paths
public import BeyondBox.RandomOscillation.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Product path laws and deterministic tail envelopes
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set BeyondBox.RandomOscillation
open scoped Classical

namespace BeyondBox.ProductDensity

/-- An absolute bound on the tails, before multiplying by the digit bound. -/
def tailSize (P : ℕ → ℝ) (k : ℕ) : ℝ := ∑' i, |P (i+k)|

def envelope (s : ℝ) (P : ℕ → ℝ) : ℝ :=
  ⨅ k : ℕ, Real.exp (s*k) * tailSize P k

def shift (Y : ℕ → ℝ) : ℕ → ℝ := fun i ↦ Y (i+1)

@[fun_prop] theorem measurable_shift : Measurable shift := by unfold shift; fun_prop

@[fun_prop] theorem measurable_tailSize (k : ℕ) : Measurable fun P ↦ tailSize P k :=
  Measurable.tsum fun i ↦ continuous_abs.measurable.comp (measurable_pi_apply (i+k))

theorem tailSize_nonneg (P : ℕ → ℝ) (k : ℕ) : 0 ≤ tailSize P k :=
  tsum_nonneg fun _ ↦ abs_nonneg _

@[fun_prop] theorem measurable_envelope (s : ℝ) : Measurable (envelope s) := by
  unfold envelope
  exact Measurable.iInf fun k ↦ measurable_const.mul (measurable_tailSize k)

theorem envelope_nonneg (s : ℝ) (P : ℕ → ℝ) : 0 ≤ envelope s P :=
  le_ciInf fun k ↦ mul_nonneg (Real.exp_pos _).le (tailSize_nonneg P k)

theorem envelope_le (s : ℝ) (P : ℕ → ℝ) (k : ℕ) :
    envelope s P ≤ Real.exp (s*k) * tailSize P k := by
  refine ciInf_le (show BddBelow (range (fun n : ℕ ↦ Real.exp (s*n) * tailSize P n)) from ?_) k
  exact ⟨0, forall_mem_range.mpr fun i ↦ mul_nonneg (Real.exp_pos _).le (tailSize_nonneg _ _)⟩

theorem path_shift (Y : ℕ → ℝ) (k : ℕ) :
    path Y (k+1) = Y 0 * path (shift Y) k := by
  rw [path, Finset.prod_range_succ', mul_comm]
  rfl

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Law of the entire path of successive products, including the initial value 1. -/
def environment (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure (ℕ → ℝ) :=
  (iid μ).map path

instance : IsProbabilityMeasure (environment μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_path.aemeasurable).mpr inferInstance

/-- The hypotheses on the iid multiplier law. -/
structure Multiplier (μ : Measure ℝ) : Prop where
  positive : ∀ᵐ y ∂μ, 0 < y
  ac : μ ≪ volume
  integrable : Integrable Real.log μ
  negative : (∫ y, Real.log y ∂μ) < 0

def rate (μ : Measure ℝ) : ℝ := -(∫ y, Real.log y ∂μ)

omit [IsProbabilityMeasure μ] in
theorem Multiplier.rate_pos (h : Multiplier μ) : 0 < rate μ := neg_pos.mpr h.negative

theorem Multiplier.summable (h : Multiplier μ) : ∀ᵐ P ∂environment μ, Summable P :=
  ae_summable_path h.positive h.integrable h.negative

end BeyondBox.ProductDensity
