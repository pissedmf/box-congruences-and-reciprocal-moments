module

public import BeyondBox.SymmetricCover.Chart
public import BeyondBox.SymmetricCover.Table
public import BeyondBox.SymmetricCover.WildFactors

/-!
# Integrating disjoint local tables on the primitive p-adic square
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

def contribution {α : Type*} (s : Set α) (w : ℝ) : α → ℝ≥0∞ :=
  s.indicator (fun _ => ENNReal.ofReal w)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} {a b : ℝ}

structure IntegralEq (μ : Measure α) (f : α → ℝ≥0∞) (a : ℝ) : Prop where
  measurable : Measurable f
  nonneg : 0 ≤ a
  eq : (∫⁻ z, f z ∂μ) = ENNReal.ofReal a

theorem IntegralEq.contribution [IsFiniteMeasure μ] {s : Set α}
    (hs : MeasurableSet s) (hw : 0 ≤ a) :
    IntegralEq μ (SymmetricCover.contribution s a) (μ.real s * a) := by
  refine ⟨measurable_const.indicator hs, mul_nonneg measureReal_nonneg hw, ?_⟩
  rw [SymmetricCover.contribution, lintegral_indicator_const hs, mul_comm (μ.real s),
    ENNReal.ofReal_mul hw, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem IntegralEq.add (h : IntegralEq μ f a) (h' : IntegralEq μ g b) :
    IntegralEq μ (fun z => f z + g z) (a + b) := by
  refine ⟨h.measurable.add h'.measurable, add_nonneg h.nonneg h'.nonneg, ?_⟩
  rw [lintegral_add_left h.measurable, h.eq, h'.eq, ENNReal.ofReal_add h.nonneg h'.nonneg]

theorem IntegralEq.tsum {f : ℕ → α → ℝ≥0∞} {v : ℕ → ℝ}
    (h : ∀ n, IntegralEq μ (f n) (v n)) (hv : Summable v) :
    IntegralEq μ (fun z => ∑' n, f n z) (∑' n, v n) := by
  have hn : ∀ n, 0 ≤ v n := fun n => (h n).nonneg
  refine ⟨Measurable.tsum (fun n => (h n).measurable), tsum_nonneg hn, ?_⟩
  rw [lintegral_tsum (fun n => (h n).measurable.aemeasurable),
    ENNReal.ofReal_tsum_of_nonneg hn hv]
  exact tsum_congr fun n => (h n).eq

theorem IntegralEq.congr (h : IntegralEq μ f a)
    (hf : ∀ z, f z = g z) (he : a = b) : IntegralEq μ g b := by
  rwa [← funext hf, ← he]

variable {p : ℕ} [Fact p.Prime]

/-- A unit neighbourhood or a valuation shell in the finite slope chart. -/
def slopeContribution (p : ℕ) [Fact p.Prime] (s : Set ℤ_[p]) (l : ℕ) :=
  contribution (onSlope (p : ℤ_[p]) s) ((p : ℝ) ^ ((1 / 7 : ℝ) * (l : ℝ)))

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
  (ν : Measure ℤ_[p]) [IsProbabilityMeasure ν] [IsAddRightInvariant ν]

theorem slope_integral {s : Set ℤ_[p]} (hs : Cylinder (p : ℤ_[p]) s) (l : ℕ) :
    IntegralEq (ν.prod ν) (slopeContribution p s l)
      ((1 - (p : ℝ)⁻¹) * (slopeLaw ν).mass s * (p : ℝ) ^ ((1 / 7 : ℝ) * (l : ℝ))) := by
  rw [← slope_mass]
  exact IntegralEq.contribution hs.slope_measurable (by positivity)

theorem slope_residue_integral {k l : ℕ} {s : Set ℤ_[p]} (hs : Cylinder (p : ℤ_[p]) s)
    (b : ℝ) (he : (1 - (p : ℝ)⁻¹) * (slopeLaw ν).mass s = b * (p : ℝ)⁻¹ ^ k) :
    IntegralEq (ν.prod ν) (slopeContribution p s l) (b * weighted p k l) := by
  have h := slope_integral ν hs l
  rw [he, mul_assoc, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)] at h
  exact h

end BeyondBox.SymmetricCover
