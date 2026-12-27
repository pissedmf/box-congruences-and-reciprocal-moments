module

public import BeyondBox.ProductDensity.Endpoint
public import BeyondBox.ProductDensity.Cylinder

/-!
# From conditional estimates to the two product constructions
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

open RandomOscillation

variable {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : D ↪ ℝ} {diff : Bool}
    {ν : Measure (ℕ → D)} [IsProbabilityMeasure ν]

/-- A model estimate on real radii, before the choice of a common even moment. -/
def Estimate (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : D ↪ ℝ) (diff : Bool)
    (ν : Measure (ℕ → D)) (p : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ (β : Measure (ℕ → ℝ)) (κ : Kernel (ℕ → ℝ) (ℕ → ℝ)),
    IsProbabilityMeasure β ∧ IsMarkovKernel κ ∧ κ ∘ₘ β = environment μ ∧
    ∀ᵐ b ∂β, ∀ᶠ R : ℝ in atTop,
      (∫ ξ, G (κ b) (fun P ↦ hat (law v ν diff P)) ξ ^ p ∂prodFreq m R) ≤ R ^ (-12*p)

omit [Fintype D] [MeasurableSingletonClass D] [IsProbabilityMeasure ν] in
theorem Estimate.relax {p : ℝ} (h : Estimate μ v diff ν p) (hp : 0 < p) :
    ∀ᶠ m : ℕ in atTop, ∃ (β : Measure (ℕ → ℝ)) (κ : Kernel (ℕ → ℝ) (ℕ → ℝ)),
      IsProbabilityMeasure β ∧ IsMarkovKernel κ ∧ κ ∘ₘ β = environment μ ∧
      ∀ᵐ b ∂β, PowerBound (m := m) (G (κ b) (fun P ↦ hat (law v ν diff P))) p := by
  filter_upwards [h] with m hm
  obtain ⟨β,κ,hβ,hκ,he,hr⟩ := hm
  refine ⟨β,κ,hβ,hκ,he,?_⟩
  filter_upwards [hr] with b hb
  filter_upwards [hb,eventually_ge_atTop (1 : ℝ)] with R hR hR'
  exact hR.trans (Real.rpow_le_rpow_of_exponent_le hR' (by linarith))

theorem Estimate.density (h : Estimate μ v diff ν 1) (hμ : Multiplier μ) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ P ∂environment μ,
      HolderDensity (law v ν diff P) α ∧ HasInterval (law v ν diff P).support := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.relax zero_lt_one)
  let m := 2*(N+1)
  obtain ⟨β,κ,hβ,hκ,he,hr⟩ := hN m (by unfold m; omega)
  refine ⟨exponent m,exponent_pos _,?_⟩
  have hρ : MeasurableHat (law v ν diff) := measurable_hat_law v ν diff
  rw [← he]
  apply density_of_power (m := m) (by unfold m; omega) (even_two_mul _) hρ _ hr
  rw [he]
  exact ae_compact_support hμ _ _ _

variable {D' : Type*} [Fintype D'] [MeasurableSpace D'] [MeasurableSingletonClass D']
    {μ' : Measure ℝ} [IsProbabilityMeasure μ'] {v' : D' ↪ ℝ} {diff' : Bool}
    {ν' : Measure (ℕ → D')} [IsProbabilityMeasure ν']

/-- Both the regularity exponent and the exceptional set of environment pairs
can be chosen independently of the nonzero direction. -/
theorem Estimate.sums {p q : ℝ} (h : Estimate μ v diff ν p) (h' : Estimate μ' v' diff' ν' q)
    (hpq : p.HolderConjugate q) (hμ : Multiplier μ) (hμ' : Multiplier μ') :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ z ∂(environment μ).prod (environment μ'), ∀ t : ℝ, t ≠ 0 →
      HolderDensity (scaled (law v ν diff z.1) (law v' ν' diff' z.2) t) α ∧
      HasInterval ((fun w : ℝ × ℝ ↦ w.1 + t*w.2) ''
        ((law v ν diff z.1).support ×ˢ (law v' ν' diff' z.2).support)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h.relax hpq.pos).and (h'.relax hpq.symm.pos))
  let m := 2*(N+1)
  obtain ⟨⟨β,κ,hβ,hκ,he,hr⟩,⟨γ,η,hγ,hη,he',hr'⟩⟩ := hN m (by unfold m; omega)
  refine ⟨exponent m,exponent_pos _,?_⟩
  have hρ : MeasurableHat (law v ν diff) := measurable_hat_law v ν diff
  have hρ' : MeasurableHat (law v' ν' diff') := measurable_hat_law v' ν' diff'
  rw [← he, ← he']
  refine all_directions (m := m) (by unfold m; omega) (even_two_mul _) hpq hρ hρ' ?_ ?_ hr hr'
  · rw [he]
    exact ae_compact_support hμ _ _ _
  · rw [he']
    exact ae_compact_support hμ' _ _ _

/-- Quantification over all prefix bounds is useful when restricting the digit measure. -/
def Estimates (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : D ↪ ℝ) (diff : Bool) : Prop :=
  ∀ {ν : Measure (ℕ → D)}, IsProbabilityMeasure ν → ∀ {C h p : ℝ},
    1 ≤ C → Prefix ν C h → 1 ≤ p → rate μ < h*p → Estimate μ v diff ν p

theorem Estimates.density (e : Estimates μ v diff) (hμ : Multiplier μ)
    {C h : ℝ} (hC : 1 ≤ C) (hν : Prefix ν C h) (hh : rate μ < h) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ P ∂environment μ,
      HolderDensity (law v ν diff P) α ∧ HasInterval (law v ν diff P).support :=
  (e inferInstance hC hν le_rfl (by simpa)).density hμ

theorem Estimates.sums (e : Estimates μ v diff) (e' : Estimates μ' v' diff')
    (hμ : Multiplier μ) (hμ' : Multiplier μ')
    {C h C' h' : ℝ} (hC : 1 ≤ C) (hν : Prefix ν C h) (hh : 0 < h)
    (hC' : 1 ≤ C') (hν' : Prefix ν' C' h') (hh' : 0 < h')
    (hgap : 1 < h / rate μ + h' / rate μ') :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ z ∂(environment μ).prod (environment μ'), ∀ t : ℝ, t ≠ 0 →
      HolderDensity (scaled (law v ν diff z.1) (law v' ν' diff' z.2) t) α ∧
      HasInterval ((fun w : ℝ × ℝ ↦ w.1 + t*w.2) ''
        ((law v ν diff z.1).support ×ˢ (law v' ν' diff' z.2).support)) := by
  obtain ⟨p,q,hpq,hp,hq⟩ := choose_conjugates hh hh' hμ.rate_pos hμ'.rate_pos hgap
  have ep := e inferInstance hC hν (Real.holderConjugate_iff.mp hpq).1.le (by rwa [mul_comm])
  have eq := e' inferInstance hC' hν' (Real.holderConjugate_iff.mp hpq.symm).1.le (by rwa [mul_comm])
  exact ep.sums eq hpq hμ hμ'

end BeyondBox.ProductDensity
