module

public import BeyondBox.ProductDensity.Density
public import BeyondBox.ProductDensity.BandEstimate
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Single and simultaneous density theorems from conditional moments
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open RandomOscillation

variable {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {β : Measure B} {κ : Kernel B Ω} [IsMarkovKernel κ]
    {ρ : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (ρ ω)] {m : ℕ}

/-- A conditional estimate with arbitrary block-dependent onset suffices. -/
theorem density_of_moments (hm : 0 < m) (hρ : MeasurableHat ρ)
    (hc : ∀ᵐ ω ∂(κ ∘ₘ β), IsCompact (ρ ω).support)
    (hmom : ∀ᵐ b ∂β, ∀ᶠ n in atTop, ∀ x : ℝ,
      (∫ ω, ‖band (ρ ω) n x‖ ^ m ∂κ b) ≤ ((2 : ℝ) ^ n)⁻¹ ^ 8) :
    ∀ᵐ ω ∂(κ ∘ₘ β), HolderDensity (ρ ω) (exponent m) ∧ HasInterval (ρ ω).support := by
  have h := uniform_decay (κ := κ) (β := β) hm (fun _ ↦ {0}) (by simp)
    (fun n x _ ω ↦ band (ρ ω) n x) (fun n x _ ↦ hρ.band n x) (by
      refine ae_of_all _ fun ω ↦ ⟨16 * Real.pi, by positivity, ?_⟩
      intro n x y t u
      refine (norm_band_sub_le (μ := ρ ω) (ν := ρ ω) (D := 0) le_rfl
        (by simp) n x y).trans ?_
      linarith [show 0 ≤ 16 * Real.pi * 4 ^ n * |t-u| by positivity]) (by
      intro A
      filter_upwards [hmom] with b hb
      filter_upwards [hb] with n hn
      exact fun x _ _ ↦ ⟨hρ.integrable (κ b) n m x, hn x⟩)
  filter_upwards [h,hc] with ω hω hcω
  exact Decay.density hm (hω 0 0 rfl) hcω

theorem density_of_power (hm : 0 < m) (he : Even m) (hρ : MeasurableHat ρ)
    (hc : ∀ᵐ ω ∂(κ ∘ₘ β), IsCompact (ρ ω).support)
    (hp : ∀ᵐ b ∂β, PowerBound (m := m) (G (κ b) (fun ω ↦ hat (ρ ω))) 1) :
    ∀ᵐ ω ∂(κ ∘ₘ β), HolderDensity (ρ ω) (exponent m) ∧ HasInterval (ρ ω).support := by
  apply density_of_moments hm hρ hc
  filter_upwards [hp] with b hb
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hb] with n hn
  intro x
  simp only [Real.rpow_one, mul_one] at hn
  refine ((hρ.moment (κ b) he n x).trans hn).trans ?_
  rw [inv_pow, ← Real.rpow_natCast ((2:ℝ) ^ n) 8, ← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)

variable {Ω' B' : Type*} [MeasurableSpace Ω'] [MeasurableSpace B']
    {β' : Measure B'} {κ' : Kernel B' Ω'} [IsMarkovKernel κ']
    {ρ' : Ω' → Measure ℝ} [∀ ω, IsProbabilityMeasure (ρ' ω)] {p q : ℝ}

theorem joint_moments (hρ : MeasurableHat ρ) (hρ' : MeasurableHat ρ')
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    (he : Even m) (hpq : p.HolderConjugate q)
    (hp : PowerBound (m := m) (G μ (fun ω ↦ hat (ρ ω))) p)
    (hq : PowerBound (m := m) (G ν (fun ω ↦ hat (ρ' ω))) q) (A : ℕ) :
    ∀ᶠ n in atTop, ∀ x : ℝ, ∀ t ∈ directions A,
      (∫ z, ‖band (scaled (ρ z.1) (ρ' z.2) t) n x‖ ^ m ∂μ.prod ν) ≤
        ((2 : ℝ) ^ n)⁻¹ ^ 8 := by
  have hj := joint_bound hpq hp hq (hρ.measurable_G μ m) (hρ'.measurable_G ν m)
    (G_mem μ ρ) (G_mem ν ρ') A
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually hj] with n hn
  intro x t ht'
  refine ((measurableHat_scaled hρ hρ' t).moment (μ.prod ν) he n x).trans ?_
  have hscaled : (fun z : Ω × Ω' ↦ hat (scaled (ρ z.1) (ρ' z.2) t)) =
      fun z s ↦ hat (ρ z.1) s * hat (ρ' z.2) (t*s) := by
    funext z s
    exact hat_scaled _ _
  rw [hscaled]
  simp_rw [G_prod (fun ω ↦ hat (ρ ω)) (fun ω ↦ hat (ρ' ω))]
  exact hn t ht'

theorem independent_mixtures (β : Measure B) (β' : Measure B') [IsProbabilityMeasure β]
    [IsProbabilityMeasure β'] (κ : Kernel B Ω) (κ' : Kernel B' Ω') [IsMarkovKernel κ]
    [IsMarkovKernel κ'] :
    (κ ∘ₘ β).prod (κ' ∘ₘ β') = (κ ∥ₖ κ') ∘ₘ (β.prod β') := by
  rw [Measure.prod_comp_right, Measure.prod_comp_left, Measure.comp_assoc,
    Kernel.parallelComp_comp_parallelComp, Kernel.id_comp, Kernel.comp_id]

variable [IsProbabilityMeasure β] [IsProbabilityMeasure β']

set_option maxHeartbeats 800000 in
/-- All nonzero directions on one full-measure event. The interval is in the
actual sum of the supports. -/
theorem all_directions (hm : 0 < m) (he : Even m) (hpq : p.HolderConjugate q)
    (hρ : MeasurableHat ρ) (hρ' : MeasurableHat ρ')
    (hc : ∀ᵐ ω ∂(κ ∘ₘ β), IsCompact (ρ ω).support)
    (hc' : ∀ᵐ ω ∂(κ' ∘ₘ β'), IsCompact (ρ' ω).support)
    (hp : ∀ᵐ b ∂β, PowerBound (m := m) (G (κ b) (fun ω ↦ hat (ρ ω))) p)
    (hq : ∀ᵐ b ∂β', PowerBound (m := m) (G (κ' b) (fun ω ↦ hat (ρ' ω))) q) :
    ∀ᵐ z ∂(κ ∘ₘ β).prod (κ' ∘ₘ β'), ∀ t : ℝ, t ≠ 0 →
      HolderDensity (scaled (ρ z.1) (ρ' z.2) t) (exponent m) ∧
      HasInterval ((fun w : ℝ × ℝ ↦ w.1 + t * w.2) '' ((ρ z.1).support ×ˢ (ρ' z.2).support)) := by
  have h : ∀ᵐ z ∂(κ ∘ₘ β).prod (κ' ∘ₘ β'), ∀ A, ∀ t ∈ directions A,
      Decay m (band (scaled (ρ z.1) (ρ' z.2) t)) := by
    rw [independent_mixtures]
    refine uniform_decay (κ := κ ∥ₖ κ') (β := β.prod β') hm directions (fun _ _ h ↦ h.1)
      (fun n x t z ↦ band (scaled (ρ z.1) (ρ' z.2) t) n x)
      (fun n x t ↦ (measurableHat_scaled hρ hρ' t).band n x) ?_ ?_
    · rw [← independent_mixtures]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hc'] with z hz
      exact scaled_lipschitz (ρ z.1) hz
    · intro A
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp, Measure.quasiMeasurePreserving_snd.ae hq]
        with b hb hb'
      rw [Kernel.parallelComp_apply]
      filter_upwards [joint_moments hρ hρ' (κ b.1) (κ' b.2) he hpq hb hb' A] with n hn
      exact fun x t ht ↦ ⟨(measurableHat_scaled hρ hρ' t).integrable _ n m x, hn x t ht⟩
  filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae hc,Measure.quasiMeasurePreserving_snd.ae hc']
    with z hz h₁ h₂
  intro t ht
  obtain ⟨A,hA⟩ := cover_directions ht
  obtain ⟨hd,a,b,hab,hs⟩ := (hz A t hA).density hm (compact_scaled_support h₁ h₂ t)
  exact ⟨hd, a, b, hab, hs.trans (scaled_support h₁ h₂ t)⟩

end BeyondBox.ProductDensity
