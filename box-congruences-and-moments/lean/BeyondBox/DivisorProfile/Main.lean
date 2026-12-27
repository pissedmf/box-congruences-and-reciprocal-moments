module

public import BeyondBox.DivisorProfile.Distribution
public import BeyondBox.DivisorProfile.Endpoint
public import BeyondBox.DivisorProfile.Convergence
public import BeyondBox.DivisorPoisson.Tail
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The divisor local law and the two distributional limits
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

open DivisorPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {V : Ω → ℕ → ℝ} {r : ℕ} {C c D δ : ℝ}

def entropy (r : ℕ) := Real.log (r+1 : ℝ)

theorem r_one_excluded : ¬ (0:ℝ) < entropy 1-1 := by
  norm_num [entropy]
  linarith [Real.log_two_lt_d9]

theorem no_band_at_critical (r : ℕ) : ¬ ∃ b : ℝ, 1+(entropy r-1) < b ∧ b < entropy r := by
  rintro ⟨b,h,h'⟩
  linarith

theorem entropy_gt_one (hr : 2 ≤ r) : 1 < entropy r := by
  rw [entropy, Real.lt_log_iff_exp_lt (by positivity)]
  exact Real.exp_one_lt_three.trans_le (by linarith [show (2:ℝ) ≤ r by exact_mod_cast hr])

theorem subcritical_band (F : Ford D) (H : Harper C c) (hu : UniformInteger μ n)
    (hr : 2 ≤ r) (hδ : 0 ≤ δ) (hd : δ < entropy r-1) :
    ∃ b, 1+δ < b ∧ BandTail μ n r b := by
  obtain ⟨b,hb,hb'⟩ := exists_between (show 1+δ < entropy r by linarith)
  exact ⟨b,hb,divisor_band_tail F H hu (by omega) (by linarith)
    (by simpa [entropy] using hb')⟩

theorem baseline_band (F : Ford D) (H : Harper C c) (hu : UniformInteger μ n)
    (hr : 2 ≤ r) : ∃ b, 1 < b ∧ BandTail μ n r b := by
  simpa only [add_zero] using subcritical_band F H hu hr (le_refl (0:ℝ))
    (sub_pos.mpr (entropy_gt_one hr))

/-- The random series of independent digits has a continuous density,
supported on the exact deterministic interval. -/
theorem c09_density (F : Ford D) (H : Harper C c) (hu : UniformInteger μ n)
    (hv : PDLaw μ V) (hm : Matched μ n V) (hr : 2 ≤ r) :
    ∀ᵐ ω ∂μ, ContinuousDensity (digitLaw r (V ω)) (density r (V ω)) ∧
      (∀ x : ℝ, (r:ℝ)/2 < |x| → density r (V ω) x = 0) ∧
      (∫ x, density r (V ω) x = 1) ∧ 0 < peak (density r (V ω)) := by
  obtain ⟨b,hb,ht⟩ := baseline_band F H hu hr
  exact continuous_density_ae hu (hv.coupled hm) (by linarith) ht

/-- C09, equation (local), simultaneously for all translates and all endpoints.
The coupling hypothesis only requires convergence in probability. -/
theorem c09_local_law (F : Ford D) (H : Harper C c) (hu : UniformInteger μ n)
    (hv : PDLaw μ V) (hm : Matched μ n V) (hr : 2 ≤ r) (hδ : 0 ≤ δ)
    (hd : δ < entropy r-1) :
    LocalLaw μ n r δ (fun ω => density r (V ω)) := by
  obtain ⟨b,hb,ht⟩ := subcritical_band F H hu hr hδ hd
  exact divisor_local_law hu (hv.coupled hm) hδ hb ht

/-- The published expected-error coupling gives a concrete instance of the local law. -/
theorem HaddadKoukoulopoulos.localLaw (hh : HaddadKoukoulopoulos μ n V)
    (F : Ford D) (H : Harper C c) (hr : 2 ≤ r) (hδ : 0 ≤ δ) (hd : δ < entropy r-1) :
    LocalLaw μ n r δ (fun ω => density r (V ω)) :=
  c09_local_law F H hh.uniform hh.toPDWeights.law hh.matched hr hδ hd

/-- C09, equation (delta). -/
theorem c09_delta (F : Ford D) (H : Harper C c) (hu : UniformInteger μ n)
    (hv : PDLaw μ V) (hm : Matched μ n V) (hr : 2 ≤ r) :
    LawLimit μ (fun X ω => Real.log X * delta ((n X ω)^r) / ((n X ω)^r).divisors.card)
      (fun x => μ.real {ω | peak (density r (V ω)) ≤ x}) := by
  obtain ⟨b,hb,ht⟩ := baseline_band F H hu hr
  exact delta_limit hu (hv.coupled hm) hb ht

/-- C09, close coprime divisor ratios, including positivity of the limit. -/
theorem c09_ratios (F : Ford D) (H : Harper C c) (hu : UniformInteger μ n)
    (hv : PDLaw μ V) (hm : Matched μ n V) (hδ : 0 ≤ δ)
    (hd : δ < Real.log 3-1) :
    LawLimit μ (fun X ω => ratioStatistic δ X (n X ω))
      (fun x => μ.real {ω | density 2 (V ω) 0 ≤ x}) ∧
      ∀ᵐ ω ∂μ, 0 < density 2 (V ω) 0 := by
  obtain ⟨b,hb,ht⟩ := subcritical_band F H hu (le_refl 2) hδ (by norm_num [entropy]; exact hd)
  have hc := hv.coupled hm
  exact ⟨(divisor_local_law hu hc hδ hb ht).ratio_distribution hu,
    hv.positive (admissible_ae hu hc (by linarith) ht)⟩

/-- In Mathlib's convergence-in-measure formulation, including the literal
supremum over all endpoint conventions. -/
theorem c09_max_error (F : Ford D) (H : Harper C c) (hu : UniformInteger μ n)
    (hv : PDLaw μ V) (hm : Matched μ n V) (hr : 2 ≤ r) (hδ : 0 ≤ δ)
    (hd : δ < entropy r-1) :
    TendstoInMeasure μ
      (fun X ω => maxWindowError r X (n X ω) (scale (1+δ) X) (density r (V ω)))
      atTop (fun _ => 0) :=
  (c09_local_law F H hu hv hm hr hδ hd).tendsto

theorem c09_canonical_density (F : Ford D) (H : Harper C c)
    (hh : HaddadKoukoulopoulos μ n V) (hr : 2 ≤ r) :
    ∀ᵐ W ∂poissonDirichlet, Continuous (density r W) ∧
      digitLaw r W = volume.withDensity (fun x => ENNReal.ofReal (density r W x)) ∧
      (∀ x : ℝ, (r:ℝ)/2 < |x| → density r W x = 0) ∧ (∫ x, density r W x = 1) := by
  obtain ⟨b,hb,ht⟩ := baseline_band F H hh.uniform hr
  have hv := hh.toPDWeights.law
  have ha := admissible_ae hh.uniform (hv.coupled hh.matched) (by linarith) ht
  filter_upwards [hv.canonical ha] with W hw
  have hf := profile_density _ hw.2.2
  have hs := digitLaw_support r hw.1 hw.2.1
  exact ⟨hf.cont, hf.withDensity, fun _ hx => profile_zero hw.2.2 hs hx,
    profile_integral hw.2.2 hs⟩

end BeyondBox.DivisorProfile
