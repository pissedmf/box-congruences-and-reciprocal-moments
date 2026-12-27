module

public import BeyondBox.DivisorProfile.Insert
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Measurability of the random Fourier series
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

section

theorem measurable_frequency (r : ℕ) :
    Measurable fun p : (ℕ → ℝ) × ℝ => transform (digitLaw r p.1) p.2 := by
  simp_rw [transform_digitLaw]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  have hd : Measurable (DivisorPoisson.digit r) := measurable_of_finite _
  unfold Function.uncurry series
  fun_prop

theorem measurable_partial (r : ℕ) (x : ℝ) (A : Set ℝ) :
    Measurable fun V : ℕ → ℝ => ∫ t in A, transform (digitLaw r V) t * phase (t*x) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  exact (measurable_frequency r).mul (continuous_phase.measurable.comp (measurable_snd.mul_const x))

theorem measurable_profile (r : ℕ) (x : ℝ) :
    Measurable fun V : ℕ → ℝ => profile (transform (digitLaw r V)) x := by
  exact Complex.continuous_re.measurable.comp ((measurable_partial r x (lowSet 0)).add
    (Measurable.tsum fun j => measurable_partial r x (bandSet j)))

theorem measurable_bandNorm (r k : ℕ) :
    Measurable fun V : ℕ → ℝ => bandNorm k (transform (digitLaw r V)) := by
  apply measurable_of_Ioi
  intro a
  obtain ⟨J,hJ,hD⟩ := TopologicalSpace.exists_countable_dense ℝ
  have h : (fun V : ℕ → ℝ => bandNorm k (transform (digitLaw r V))) ⁻¹' Set.Ioi a =
      ⋃ x ∈ J, {V | a < ‖band k (transform (digitLaw r V)) x‖} := by
    ext V
    rw [Set.mem_preimage, Set.mem_Ioi, bandNorm, lt_ciSup_iff (band_bdd _ _)]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨x,hx⟩
      have hc := (continuous_band k (continuous_transform (digitLaw r V))).norm
      have hu := hc.continuousAt (x := x) (lt_mem_nhds hx)
      obtain ⟨y,hy,hy'⟩ := hD.inter_nhds_nonempty hu
      exact ⟨y,hy,hy'⟩
    · rintro ⟨x,_,hx⟩
      exact ⟨x,hx⟩
  rw [h]
  exact MeasurableSet.biUnion hJ fun x _ =>
    measurableSet_lt measurable_const (measurable_partial r x (bandSet k)).norm

theorem measurable_bands_sum (r : ℕ) :
    MeasurableSet {V : ℕ → ℝ | Summable fun k => bandNorm k (transform (digitLaw r V))} := by
  apply measurableSet_exists_tendsto
  intro s
  exact Finset.measurable_fun_sum s fun i _ => measurable_bandNorm r i

end

/-! ## Poisson–Dirichlet order and positivity of the limiting ternary profile -/

section

def stick (U : ℕ → ℝ) (i : ℕ) := (1-U i) * ∏ j ∈ range i, U j

theorem stick_difference (U : ℕ → ℝ) (i : ℕ) :
    stick U i = (∏ j ∈ range i, U j) - ∏ j ∈ range (i+1), U j := by
  rw [stick, prod_range_succ]
  ring

theorem stick_chi : -(∫ u, Real.log u ∂unitUniform) = 1 := by
  rw [unitUniform, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1), integral_log_from_zero]
  norm_num

@[fun_prop] theorem measurable_stick : Measurable stick := by
  unfold stick
  fun_prop

theorem stick_prepend (U : ℕ → ℝ) (u : ℝ) :
    stick (prepend (U,u)) = firstStick u (stick U) := by
  funext i
  cases i with
  | zero => simp [stick, firstStick, prepend]
  | succ i =>
    rw [stick, prod_range_succ']
    simp only [prepend, firstStick, stick]
    ring

def admissible (r : ℕ) (V : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ V i) ∧ HasSum V 1 ∧ Summable (fun k => bandNorm k (transform (digitLaw r V)))

theorem measurable_admissible (r : ℕ) : MeasurableSet {V | admissible r V} := by
  simp only [admissible, Set.ofPred_and, Set.ofPred_forall]
  refine (MeasurableSet.iInter (fun i => measurableSet_le measurable_const
    (measurable_pi_apply i))).inter (MeasurableSet.inter ?_ (measurable_bands_sum r))
  exact measurableSet_tendsto_fun (l := (atTop : Filter (Finset ℕ)))
    (f := fun s (V : ℕ → ℝ) => ∑ i ∈ s, V i)
    (fun s => Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
    (measurable_const (a := (1:ℝ)))

theorem admissible_reindex (r : ℕ) (V : ℕ → ℝ) (e : ℕ ≃ ℕ) :
    admissible r (V ∘ e) ↔ admissible r V := by
  unfold admissible
  rw [law_reindex, e.hasSum_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact h j
  · exact fun h i => h (e i)

def density (r : ℕ) (V : ℕ → ℝ) := profile (transform (digitLaw r V))

theorem positive_from_unsorted
    (ha : ∀ᵐ U ∂iid unitUniform, admissible 2 (stick U)) :
    ∀ᵐ U ∂iid unitUniform, 0 < density 2 (stick U) 0 := by
  apply stationary_positive (iid unitUniform) prepend (prepend_preserving _)
    (fun U => digitLaw 2 (stick U)) (fun U => density 2 (stick U))
    ((measurable_profile 2 0).comp measurable_stick)
  · filter_upwards [ha] with U hU
    exact ⟨profile_density _ hU.2.2, profile_integral hU.2.2
      (digitLaw_support 2 hU.1 hU.2.1)⟩
  · have hfst : MeasurePreserving Prod.fst ((iid unitUniform).prod unitUniform)
        (iid unitUniform) := measurePreserving_fst
    have hsnd : MeasurePreserving Prod.snd ((iid unitUniform).prod unitUniform)
        unitUniform := measurePreserving_snd
    have hu : ∀ᵐ p ∂(iid unitUniform).prod unitUniform, p.2 ∈ Set.Ioo (0:ℝ) 1 :=
      hsnd.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hfst.quasiMeasurePreserving.ae ha,hu] with p hp hpu
    rw [stick_prepend]
    exact digitLaw_step hpu.1 hp.2.1.summable

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℕ → ℝ}

/-- Stick-breaking presentation of the Poisson–Dirichlet weights, up to
the permutation that orders the positive sticks. -/
def RankedPD (μ : Measure Ω) (V : Ω → ℕ → ℝ) : Prop :=
  ∃ U : Ω → ℕ → ℝ, MeasurePreserving U μ (iid unitUniform) ∧
    ∀ᵐ ω ∂μ, ∃ e : ℕ ≃ ℕ, V ω = stick (U ω) ∘ e

theorem RankedPD.positive (h : RankedPD μ V) (ha : ∀ᵐ ω ∂μ, admissible 2 (V ω)) :
    ∀ᵐ ω ∂μ, 0 < density 2 (V ω) 0 := by
  obtain ⟨U,hU,he⟩ := h
  have ha' : ∀ᵐ z ∂iid unitUniform, admissible 2 (stick z) := by
    rw [← hU.map_eq, ae_map_iff hU.measurable.aemeasurable (p := fun z => admissible 2 (stick z))
      (measurable_stick (measurable_admissible 2))]
    filter_upwards [ha,he] with ω hω hω'
    obtain ⟨e,hv⟩ := hω'
    rwa [hv, admissible_reindex] at hω
  filter_upwards [hU.quasiMeasurePreserving.ae (positive_from_unsorted ha'),he] with ω hω hω'
  obtain ⟨e,hv⟩ := hω'
  rw [hv, density, law_reindex]
  exact hω

end

end BeyondBox.DivisorProfile
