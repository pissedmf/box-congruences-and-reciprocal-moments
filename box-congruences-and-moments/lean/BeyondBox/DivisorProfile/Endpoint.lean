module

public import BeyondBox.DivisorProfile.Coupling
public import BeyondBox.DivisorProfile.PD
public import BeyondBox.DivisorProfile.Delta
public import BeyondBox.DivisorProfile.Ratios

/-!
# Conditional divisor local law and its two limits
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {V : Ω → ℕ → ℝ} {r : ℕ} {b δ : ℝ}

theorem admissible_ae (hu : UniformInteger μ n) (hc : FactorCoupling μ n V)
    (hb : 0 < b) (ht : BandTail μ n r b) : ∀ᵐ ω ∂μ, admissible r (V ω) := by
  filter_upwards [hc.simplex, summable_ae hb ht (hc.low r hu)
    (fun ω => continuous_transform _)] with ω hω hs
  exact ⟨hω.1,hω.2.1,hs⟩

theorem continuous_density_ae (hu : UniformInteger μ n) (hc : FactorCoupling μ n V)
    (hb : 0 < b) (ht : BandTail μ n r b) :
    ∀ᵐ ω ∂μ, ContinuousDensity (digitLaw r (V ω)) (density r (V ω)) ∧
      (∀ x : ℝ, (r:ℝ)/2 < |x| → density r (V ω) x = 0) ∧
      (∫ x, density r (V ω) x = 1) ∧ 0 < peak (density r (V ω)) := by
  filter_upwards [admissible_ae hu hc hb ht] with ω hω
  have hs := digitLaw_support r hω.1 hω.2.1
  exact ⟨profile_density _ hω.2.2,fun _ hx => profile_zero hω.2.2 hs hx,
    profile_integral hω.2.2 hs, peak_pos hω.2.2 hs⟩

theorem divisor_local_law (hu : UniformInteger μ n) (hc : FactorCoupling μ n V)
    (hδ : 0 ≤ δ) (hb : 1+δ < b) (ht : BandTail μ n r b) :
    LocalLaw μ n r δ (fun ω => density r (V ω)) :=
  localLaw_of_bands hu hδ hb ht (hc.low r hu)
    (fun _ => continuous_transform _) (fun _ => norm_transform_le _)

theorem delta_limit (hu : UniformInteger μ n) (hc : FactorCoupling μ n V)
    (hb : 1 < b) (ht : BandTail μ n r b) :
    LawLimit μ (fun X ω => Real.log X * delta ((n X ω)^r) / ((n X ω)^r).divisors.card)
      (fun x => μ.real {ω | peak (density r (V ω)) ≤ x}) :=
  delta_distribution hu hb ht (hc.low r hu)
    (fun _ => continuous_transform _) (fun _ => norm_transform_le _)

theorem ratio_limit (hu : UniformInteger μ n) (hc : FactorCoupling μ n V)
    (hv : RankedPD μ V) (hδ : 0 ≤ δ) (hb : 1+δ < b) (ht : BandTail μ n 2 b) :
    LawLimit μ (fun X ω => ratioStatistic δ X (n X ω))
      (fun x => μ.real {ω | density 2 (V ω) 0 ≤ x}) ∧
      ∀ᵐ ω ∂μ, 0 < density 2 (V ω) 0 :=
  ⟨(divisor_local_law hu hc hδ hb ht).ratio_distribution hu,
    hv.positive (admissible_ae hu hc (by linarith) ht)⟩

end BeyondBox.DivisorProfile
