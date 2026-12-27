module

public import BeyondBox.DivisorProfile.Delta
public import BeyondBox.DivisorProfile.Ratios
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Suprema and convergence in measure
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

theorem ContinuousDensity.withDensity {ν : Measure ℝ} [IsFiniteMeasure ν] {f : ℝ → ℝ}
    (h : ContinuousDensity ν f) :
    ν = volume.withDensity (fun x => ENNReal.ofReal (f x)) := by
  apply Measure.ext_of_Ioc
  intro a b _
  have hi : IntegrableOn f (Set.Ioc a b) :=
    h.cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall h.nonneg), ← h.mass, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {r : ℕ} {δ b : ℝ} {f : Ω → ℝ → ℝ}

theorem InProb.tendstoInMeasure {Z : ℝ → Ω → ℝ} {Y : Ω → ℝ} (h : InProb μ Z Y) :
    TendstoInMeasure μ Z atTop Y := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun _ => hx.trans_le measureReal_nonneg
  · intro x hx
    filter_upwards [h (ε/2) (half_pos hε) (x/2) (half_pos hx)] with X hX
    refine lt_of_le_of_lt ((measureReal_mono ?_).trans hX) (half_lt_self hx)
    intro ω hw hw'
    change ε ≤ dist (Z X ω) (Y ω) at hw
    rw [Real.dist_eq] at hw
    exact (half_lt_self hε).not_ge (hw.trans hw')

theorem InProb.nativeLaw {Z : ℝ → Ω → ℝ} {Y : Ω → ℝ} (h : InProb μ Z Y)
    (hm : ∀ X, Measurable (Z X)) :
    TendstoInDistribution Z atTop Y (fun _ => μ) μ :=
  h.tendstoInMeasure.tendstoInDistribution fun X => (hm X).aemeasurable

abbrev Windows (w : ℝ) :=
  {p : ℝ × Set ℝ // MeasurableSet p.2 ∧
    Set.Ioo p.1 (p.1+w) ⊆ p.2 ∧ p.2 ⊆ Set.Icc p.1 (p.1+w)}

def canonicalWindow (w : ℝ) : Windows w :=
  ⟨(0, Set.Ioc 0 (0+w)), measurableSet_Ioc, Set.Ioo_subset_Ioc_self, Set.Ioc_subset_Icc_self⟩

def windowError (r : ℕ) (X : ℝ) (n : ℕ) (w : ℝ) (f : ℝ → ℝ) (p : Windows w) :=
  |(countDiv r X n p.val.2 : ℝ) / (n^r).divisors.card / w - f p.val.1|

def maxWindowError (r : ℕ) (X : ℝ) (n : ℕ) (w : ℝ) (f : ℝ → ℝ) :=
  ⨆ p : Windows w, windowError r X n w f p

theorem WindowApprox.uniformError {X ε w : ℝ} {n : ℕ} {g : ℝ → ℝ}
    (h : WindowApprox r X n w ε g) : |maxWindowError r X n w g - 0| ≤ ε := by
  have hne : Nonempty (Windows w) := ⟨canonicalWindow _⟩
  have hub (p : Windows w) : windowError r X n w g p ≤ ε :=
    h _ _ p.property.1 p.property.2.1 p.property.2.2
  have hb : BddAbove (Set.range (windowError r X n w g)) := by
    refine ⟨ε,?_⟩
    rintro _ ⟨p,rfl⟩
    exact hub p
  have hp : 0 ≤ maxWindowError r X n w g :=
    (show 0 ≤ windowError r X n w g (canonicalWindow w) from abs_nonneg _).trans
      (le_ciSup hb _)
  rw [sub_zero, abs_of_nonneg hp]
  exact ciSup_le hub

theorem LocalLaw.tendsto (h : LocalLaw μ n r δ f) :
    TendstoInMeasure μ
      (fun X ω => maxWindowError r X (n X ω) (scale (1+δ) X) (f ω)) atTop (fun _ => 0) := by
  apply InProb.tendstoInMeasure
  intro ε hε η hη
  filter_upwards [h ε hε η hη] with X hX
  exact hX.mono fun _ hw => hw.uniformError

theorem LocalLaw.ratio_native (h : LocalLaw μ n 2 δ f) (hu : UniformInteger μ n)
    (hm : ∀ X, Measurable (n X)) :
    TendstoInDistribution (fun X ω => ratioStatistic δ X (n X ω)) atTop
      (fun ω => f ω 0) (fun _ => μ) μ :=
  (h.ratio_in_probability hu).nativeLaw fun X =>
    (measurable_of_countable (ratioStatistic δ X)).comp (hm X)

theorem delta_native {G : Ω → ℝ → ℂ} (hu : UniformInteger μ n) (hb : 1 < b)
    (ht : BandTail μ n r b) (ha : LowAgreement μ n r G)
    (hG : ∀ ω, Continuous (G ω)) (hG' : ∀ ω t, ‖G ω t‖ ≤ 1) (hm : ∀ X, Measurable (n X)) :
    TendstoInDistribution
      (fun X ω => Real.log X * delta ((n X ω)^r) / ((n X ω)^r).divisors.card)
      atTop (fun ω => peak (profile (G ω))) (fun _ => μ) μ :=
  (delta_in_probability hu hb ht ha hG hG').nativeLaw fun X =>
    (measurable_of_countable (fun m : ℕ => Real.log X * delta (m^r) / (m^r).divisors.card)).comp
      (hm X)

end BeyondBox.DivisorProfile
