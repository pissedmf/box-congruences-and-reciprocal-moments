module

public import BeyondBox.RandomOscillation.Conditional
public import BeyondBox.DigitMatrix.Rank
public import BeyondBox.DigitMatrix.Anti
public import BeyondBox.DigitMatrix.Volume

/-!
# Conditional band moments for random products
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real BeyondBox.ProductDensity BeyondBox.DigitMatrix
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped ProbabilityTheory

variable {D : Type*} [Fintype D] [Nonempty D] [MeasurableSpace D] [MeasurableSingletonClass D]
  {p h C χ : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {ν : Measure (ℕ → D)} [IsProbabilityMeasure ν]

/-- C08, integrated estimate for every sufficiently large moment order.
The conditional measure on paths is given by an actual Markov kernel. -/
theorem eventually_endpoint_Lp (v : D ↪ ℝ) (dif : Bool)
    (hC : 1 ≤ C) (hν : Prefix ν C h) (ha : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable log μ) (hχ : 0 < χ) (he : (∫ u, log u ∂μ) = -χ)
    (hp' : 1 ≤ p) (hgap : χ < h*p) :
    ∀ᶠ m : ℕ in atTop, ∃ l : ℕ, ∀ᵐ y ∂endpointLaw μ l, ∀ᶠ R : ℝ in atTop,
      (∫ ξ, G (endpointKernel μ l y) (fun P => hat (law v ν dif P)) ξ ^ p ∂bandMeasure m R) ≤
        R ^ (-12*p) := by
  obtain ⟨Δ,hΔ,hg⟩ := digit_gap v
  have hh : 0 < h := pos_of_mul_pos_left (hχ.trans hgap) (zero_le_one.trans hp')
  apply eventually_endpoint_Lp_of_inputs v dif hC hν ha hp hi hχ he hp' hgap hΔ
  · exact fun _ _ dif wp => rank_bound v dif wp
  · exact anti_bound v hC hh hΔ hg
  · exact fun m _ hB => profile_volume (dictionary m v) hB

/-- The equivalent mixture form consumed by the density and scaled-sum theorems. -/
theorem eventually_model_Lp (v : D ↪ ℝ) (dif : Bool)
    (hC : 1 ≤ C) (hν : Prefix ν C h) (ha : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable log μ) (hχ : 0 < χ) (he : (∫ u, log u ∂μ) = -χ)
    (hp' : 1 ≤ p) (hgap : χ < h*p) :
    ∀ᶠ m : ℕ in atTop, ∃ (β : Measure (ℕ → ℝ)) (θ : Kernel (ℕ → ℝ) (ℕ → ℝ)),
      IsProbabilityMeasure β ∧ IsMarkovKernel θ ∧ θ ∘ₘ β = (iid μ).map path ∧
      ∀ᵐ y ∂β, ∀ᶠ R : ℝ in atTop,
        (∫ ξ, G (θ y) (fun P => hat (law v ν dif P)) ξ ^ p ∂bandMeasure m R) ≤
          R ^ (-12*p) := by
  filter_upwards [eventually_endpoint_Lp v dif hC hν ha hp hi hχ he hp' hgap] with m hm
  obtain ⟨l,hl⟩ := hm
  exact ⟨endpointLaw μ l,endpointKernel μ l,inferInstance,inferInstance,endpoint_mix _ _,hl⟩

/-- The band moments needed for the density criterion. The same exceptional environment
set works for every spatial point and every sufficiently large dyadic band. -/
theorem conditional_band_at_endpoints (v : D ↪ ℝ) (dif : Bool)
    (hC : 1 ≤ C) (hν : Prefix ν C h) (ha : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable log μ) (hχ : 0 < χ) (he : (∫ u, log u ∂μ) = -χ)
    (hgap : χ < h) :
    ∃ m l : ℕ, 0 < m ∧ Even m ∧
      ∀ᵐ y ∂endpointLaw μ l, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
        (∫ P, ‖band (law v ν dif P) n x‖ ^ m ∂endpointKernel μ l y) ≤ ((2:ℝ)^n)⁻¹ ^ 8 := by
  have h := eventually_endpoint_Lp v dif hC hν ha hp hi hχ he le_rfl (by simpa using hgap)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let m := 2*(N+1)
  have hm : Even m := even_two_mul _
  obtain ⟨l,hG⟩ := hN m (by unfold m; omega)
  refine ⟨m,l,by unfold m; omega,hm,?_⟩
  filter_upwards [hG] with y hy
  exact eventually_band_moment hm (measurable_hat_law v ν dif) hy

theorem conditional_band_moment (v : D ↪ ℝ) (dif : Bool)
    (hC : 1 ≤ C) (hν : Prefix ν C h) (ha : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable log μ) (hχ : 0 < χ) (he : (∫ u, log u ∂μ) = -χ)
    (hgap : χ < h) :
    ∃ (m : ℕ) (β : Measure (ℕ → ℝ)) (θ : Kernel (ℕ → ℝ) (ℕ → ℝ)),
      0 < m ∧ Even m ∧ IsProbabilityMeasure β ∧ IsMarkovKernel θ ∧
      θ ∘ₘ β = (iid μ).map path ∧
      ∀ᵐ y ∂β, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
        (∫ P, ‖band (law v ν dif P) n x‖ ^ m ∂θ y) ≤ ((2:ℝ)^n)⁻¹ ^ 8 := by
  obtain ⟨m,l,hm,heven,hG⟩ := conditional_band_at_endpoints v dif hC hν ha hp hi hχ he hgap
  exact ⟨m,endpointLaw μ l,endpointKernel μ l,hm,heven,inferInstance,inferInstance,
    endpoint_mix _ _,hG⟩

end BeyondBox.RandomOscillation
