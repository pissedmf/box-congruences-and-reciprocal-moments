module

public import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# Averaging translates of an arbitrary bounded window

These are two directions of a multiplicity form of Blichfeldt's principle.
Finite upper bounds suffice even when the lattice is presented as an infinite
type. The lower bound needs only a finite witness for each translate.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module
open scoped ENNReal

namespace BeyondBox.Lattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

def tile := ZSpan.fundamentalDomain ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)

def hits (S : Set E) (x : E) : ℝ≥0∞ :=
  ∑' v : L, S.indicator (1 : E → ℝ≥0∞) ((v : E) + x)

theorem average {S : Set E} (hS : MeasurableSet S) :
    μ S = ∫⁻ x in tile L, hits L S x ∂μ := by
  have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  have h : IsAddFundamentalDomain L (tile L) μ :=
    ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) μ
  rw [← lintegral_indicator_one hS, h.lintegral_eq_tsum'']
  unfold hits
  exact (lintegral_tsum (f := fun v : L => fun x : E =>
    S.indicator (1 : E → ℝ≥0∞) ((v : E) + x)) fun v =>
      ((measurable_const.indicator hS).comp (measurable_const.add measurable_id)).aemeasurable).symm

open scoped Classical in
omit [FiniteDimensional ℝ E] [BorelSpace E] [IsZLattice ℝ L]
    [NormedSpace ℝ E] [MeasurableSpace E] [DiscreteTopology L] in
theorem partial_sum (S : Set E) (x : E) (T : Finset L) :
    ∑ v ∈ T, S.indicator (1 : E → ℝ≥0∞) ((v : E) + x) =
      ((T.filter fun v : L => (v : E) + x ∈ S).card : ℝ≥0∞) := by
  classical
  simp only [Set.indicator, Pi.one_apply, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

theorem measure_le_of_card_le {S : Set E} (hS : MeasurableSet S) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (x : E) (T : Finset L), (∀ v ∈ T, (v : E) + x ∈ S) → (T.card : ℝ) ≤ C) :
    μ.real S ≤ C * ZLattice.covolume L μ := by
  classical
  have hh (x : E) : hits L S x ≤ ENNReal.ofReal C := by
    rw [hits, tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    rw [partial_sum]
    simpa using ENNReal.ofReal_le_ofReal
      (h x (T.filter fun v : L => (v : E) + x ∈ S) (fun _ hv => (Finset.mem_filter.mp hv).2))
  have he : μ S ≤ ENNReal.ofReal C * μ (tile L) := by
    rw [average μ L hS, ← setLIntegral_const]
    exact lintegral_mono hh
  have hf : μ (tile L) ≠ ∞ :=
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) μ)]
  exact hr

theorem le_measure_of_le_card {S : Set E} (hS : MeasurableSet S) (hf : μ S ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : E, ∃ T : Finset L, (∀ v ∈ T, (v : E) + x ∈ S) ∧ C ≤ (T.card : ℝ)) :
    C * ZLattice.covolume L μ ≤ μ.real S := by
  classical
  have hh (x : E) : ENNReal.ofReal C ≤ hits L S x := by
    obtain ⟨T, ht, hc⟩ := h x
    unfold hits
    refine le_trans ?_ (sum_le_tsum T)
    rw [partial_sum, Finset.filter_eq_self.mpr ht]
    simpa using ENNReal.ofReal_le_ofReal hc
  have he : ENNReal.ofReal C * μ (tile L) ≤ μ S := by
    rw [average μ L hS, ← setLIntegral_const]
    exact lintegral_mono hh
  have hr := ENNReal.toReal_mono hf he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hr
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) μ)]
  exact hr

end BeyondBox.Lattice
