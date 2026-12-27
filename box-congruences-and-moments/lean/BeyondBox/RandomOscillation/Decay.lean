module

public import BeyondBox.ProductDensity.Bands
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Conditional Riemann–Lebesgue bounds and a measurable uniform cutoff
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped Topology

variable {l : ℕ} {ν : Measure (Fin l → ℝ)} {δ : ℝ}

/-- Fourier transform of the conditional law of the interior products. -/
def osc (ν : Measure (Fin l → ℝ)) (z : Fin l → ℝ) : ℂ :=
  ∫ w, wave (-(∑ i, z i * w i)) ∂ν

lemma norm_osc_le_one [IsProbabilityMeasure ν] (z : Fin l → ℝ) : ‖osc ν z‖ ≤ 1 := by
  simpa [osc] using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun w => wave (-(∑ i, z i * w i))) (C := 1) (ae_of_all _ fun _ => (norm_wave _).le)

lemma continuous_osc [IsFiniteMeasure ν] : Continuous (osc ν) := by
  unfold osc
  refine continuous_of_dominated (bound := fun _ => 1) (fun _ => ?_) (fun _ => ?_)
    (integrable_const _) (ae_of_all _ fun _ => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun _ => (norm_wave _).le
  · fun_prop

/-- A coordinate vector as a linear form. The operator norm dominates
each coefficient, even though the ambient space has the supremum norm. -/
def dual (z : Fin l → ℝ) : StrongDual ℝ (Fin l → ℝ) :=
  ∑ i, z i • (ContinuousLinearMap.proj i : StrongDual ℝ (Fin l → ℝ))

lemma dual_apply (z v : Fin l → ℝ) : dual z v = ∑ i, z i * v i := by
  simp [dual]

lemma coord_le_dual (z : Fin l → ℝ) (i : Fin l) : |z i| ≤ ‖dual z‖ := by
  have h := (dual z).le_opNorm (Pi.single i 1)
  simpa [dual_apply, Pi.single_apply, Pi.norm_single, Real.norm_eq_abs] using h

/-- Conditional Riemann–Lebesgue decay uniformly outside a cube. -/
lemma osc_eventually [IsFiniteMeasure ν] (ha : ν ≪ volume) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ z : Fin l → ℝ, ∀ i, (k : ℝ) < |z i| → ‖osc ν z‖ ≤ δ := by
  let f (w : Fin l → ℝ) : ℂ := (ν.rnDeriv volume w).toReal
  have ht := tendsto_integral_exp_smul_cocompact f volume
  obtain ⟨A,hA,hout⟩ := mem_cocompact.mp
    (ht.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < δ by simpa)))
  obtain ⟨B,hB⟩ := hA.isBounded.exists_norm_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with k hk
  intro z i hi
  have hz : dual z ∈ Aᶜ := fun h => hi.not_ge ((coord_le_dual z i).trans ((hB _ h).trans hk))
  have ht' : ‖∫ w, Real.fourierChar (-(dual z w)) • f w‖ < δ := hout hz
  unfold osc
  rw [← integral_rnDeriv_smul ha]
  simpa only [dual_apply, f, wave, Circle.smul_def, Complex.real_smul, smul_eq_mul, mul_comm]
    using ht'.le

variable {E : Type*} [MeasurableSpace E] (κ : Kernel E (Fin l → ℝ)) [IsMarkovKernel κ]

/-- The block products for which the conditional decay fails at radius `k`. -/
def failure (δ : ℝ) (k : ℕ) : Set E :=
  {u | ∃ z : Fin l → ℝ, ∃ i, (k:ℝ) < |z i| ∧ δ < ‖osc (κ u) z‖}

omit [IsMarkovKernel κ] in
lemma measurable_osc (z : Fin l → ℝ) : Measurable fun u => osc (κ u) z := by
  have h : Continuous fun w : Fin l → ℝ => wave (-(∑ i, z i*w i)) := by fun_prop
  exact (h.stronglyMeasurable.integral_kernel (κ := κ)).measurable

lemma measurableSet_failure (δ : ℝ) (k : ℕ) : MeasurableSet (failure κ δ k) := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Fin l → ℝ)
  have := hD.to_subtype
  have hset : failure κ δ k =
      {u | ∃ z : D, ∃ i, (k:ℝ) < |z.val i| ∧ δ < ‖osc (κ u) z.val‖} := by
    ext u
    constructor
    · rintro ⟨z,i,hz,hu⟩
      let O := {v : Fin l → ℝ | (k:ℝ) < |v i| ∧ δ < ‖osc (κ u) v‖}
      have hopen : IsOpen O :=
        (isOpen_lt continuous_const (continuous_apply i).abs).inter
          (isOpen_lt continuous_const continuous_osc.norm)
      obtain ⟨v,hv,hv'⟩ := hd.exists_mem_open hopen ⟨z,hz,hu⟩
      exact ⟨⟨v,hv⟩,i,hv'⟩
    · rintro ⟨z,i,hz,hu⟩
      exact ⟨z.val,i,hz,hu⟩
  rw [hset]
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun i => ?_
  by_cases h : (k:ℝ) < |z.val i|
  · simpa only [h, true_and] using
      measurableSet_lt (measurable_const (a := δ)) (measurable_osc κ z.val).norm
  · simp [h]

def fails (δ : ℝ) (k : ℕ) : E → ℝ :=
  (failure κ δ k).indicator (fun _ => 1)

lemma measurable_fails (δ : ℝ) (k : ℕ) : Measurable (fails κ δ k) :=
  measurable_const.indicator (measurableSet_failure _ _ _)

omit [IsMarkovKernel κ] in
lemma norm_fails_le (δ : ℝ) (k : ℕ) (u : E) : ‖fails κ δ k u‖ ≤ 1 := by
  by_cases h : u ∈ failure κ δ k <;> simp [fails, h]

/-- One deterministic cutoff suffices for all blocks outside a set of
arbitrarily small probability over the conditioning parameter. -/
theorem exists_cutoff {β : Measure E} [IsFiniteMeasure β] {η : ℝ}
    (ha : ∀ᵐ u ∂β, κ u ≪ volume) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ k, (∫ u, fails κ δ k u ∂β) < η := by
  have hlim : ∀ᵐ u ∂β, Tendsto (fun k => fails κ δ k u) atTop (𝓝 0) := by
    filter_upwards [ha] with u hu
    apply tendsto_const_nhds.congr'
    filter_upwards [osc_eventually hu hδ] with k hk
    have hno : u ∉ failure κ δ k := by
      rintro ⟨z,i,hi,hz⟩
      exact hz.not_ge (hk z i hi)
    exact (Set.indicator_of_notMem hno _).symm
  have ht := tendsto_integral_of_dominated_convergence
    (F := fun k => fails κ δ k) (f := fun _ => (0:ℝ)) (fun _ => 1)
    (fun k => (measurable_fails κ δ k).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ (norm_fails_le κ δ k)) hlim
  simpa only [integral_zero] using (ht.eventually (gt_mem_nhds
    (show (∫ _u, (0:ℝ) ∂β) < η by simpa))).exists

end BeyondBox.RandomOscillation
