module

public import BeyondBox.DivisorProfile.Sticks

/-!
# The expected error coupling implies matching in probability
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

variable {Ω : Type*} [MeasurableSpace Ω]

structure PDWeights (μ : Measure Ω) (V : Ω → ℕ → ℝ) : Prop where
  measurable : ∀ i, Measurable (fun ω => V ω i)
  weights : RankedPD μ V
  ranked : ∀ᵐ ω ∂μ, Antitone (V ω)

/-- Matching in probability of the full sequence of logarithms, including
multiplicities, expressed by all finite partial sums of the absolute error. -/
def Matched (μ : Measure Ω) (n : ℝ → Ω → ℕ) (V : Ω → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ X : ℝ in atTop, Risk μ δ (fun ω =>
      ∃ Q, SortedFactors (n X ω) Q ∧ PrefixError (weight X Q) (V ω) ε)

/-- The upper bound of Haddad and Koukoulopoulos, Theorem 1.
The variable E may be the full sum over prime factors in that theorem. -/
structure HaddadKoukoulopoulos (μ : Measure Ω) (n : ℝ → Ω → ℕ) (V : Ω → ℕ → ℝ)
    : Prop extends PDWeights μ V where
  uniform : UniformInteger μ n
  bound : ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, ∃ E : Ω → ℝ, Integrable E μ ∧
    (∫ ω, E ω ∂μ) ≤ C ∧ ∀ᵐ ω ∂μ, ∃ Q, SortedFactors (n X ω) Q ∧
      ∀ k : ℕ, ∑ i ∈ range k, |Real.log (Q i) - V ω i * Real.log X| ≤ E ω

variable {μ : Measure Ω} {n : ℝ → Ω → ℕ} {V : Ω → ℕ → ℝ}

theorem PDWeights.coupled (h : PDWeights μ V) (hm : Matched μ n V) :
    FactorCoupling μ n V :=
  ⟨h.measurable, h.weights.simplex h.ranked, hm⟩

theorem unscaled_error {X ε : ℝ} {Q : ℕ → ℕ} {W : ℕ → ℝ} (hx : 1 < X)
    (h : ∀ k : ℕ, ∑ i ∈ range k, |Real.log (Q i) - W i * Real.log X| ≤ ε * Real.log X) :
    PrefixError (weight X Q) W ε := by
  intro k
  have hl := Real.log_pos hx
  have hterm (i : ℕ) : |weight X Q i - W i| =
      |Real.log (Q i) - W i * Real.log X| / Real.log X := by
    rw [weight, div_sub' hl.ne', mul_comm (Real.log X), abs_div, abs_of_pos hl]
  simp_rw [hterm]
  rw [← sum_div]
  exact (div_le_iff₀ hl).mpr (h k)

theorem HaddadKoukoulopoulos.matched [IsProbabilityMeasure μ]
    (hh : HaddadKoukoulopoulos μ n V) : Matched μ n V := by
  obtain ⟨C,hC⟩ := hh.bound
  intro ε hε δ hδ
  have hlim := (Real.tendsto_log_atTop.const_mul_atTop hε).atTop_mul_const hδ
  filter_upwards [hC, hlim.eventually (eventually_ge_atTop C),
    eventually_gt_atTop (1:ℝ)] with X hX hL hx
  obtain ⟨E,hE,hi,ha⟩ := hX
  have hnonneg : 0 ≤ᵐ[μ] E := by
    filter_upwards [ha] with ω hω
    obtain ⟨_,_,he⟩ := hω
    simpa using he 0
  have hr : Risk μ δ (fun ω => E ω < ε * Real.log X) := by
    simp only [Risk, not_lt]
    exact le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg hnonneg hE
      (ε * Real.log X)).trans (hi.trans hL)) (mul_pos hε (Real.log_pos hx))
  refine (hr.and_ae ha).mono ?_
  rintro ω ⟨hω,Q,hq,he⟩
  exact ⟨Q,hq,unscaled_error hx fun k => (he k).trans hω.le⟩

end BeyondBox.DivisorProfile
