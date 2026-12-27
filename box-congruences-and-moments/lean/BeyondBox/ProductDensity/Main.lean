module

public import BeyondBox.ProductDensity.Poisson
public import BeyondBox.RandomOscillation.Main

/-!
# Random product series, sharp thresholds and every direction
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set BeyondBox.RandomOscillation
open scoped Classical

namespace BeyondBox.ProductDensity

variable {D : Type*} [Fintype D] [Nonempty D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : D ↪ ℝ} {diff : Bool}
    {ν : Measure (ℕ → D)} [IsProbabilityMeasure ν]

/-- Discharge the integrated moment estimates with the block argument. -/
theorem model_estimates (hμ : Multiplier μ) (v : D ↪ ℝ) (diff : Bool) :
    Estimates μ v diff := by
  intro ν hν C h p hC hpre hp hgap
  exact eventually_model_Lp v diff hC hpre hμ.ac hμ.positive hμ.integrable
    hμ.rate_pos (by simp [rate]) hp hgap

/-- C08, main theorem. The exponent does not depend on the sampled path.
Here false selects product weights and true selects successive differences. -/
theorem density (hμ : Multiplier μ) (v : D ↪ ℝ) (diff : Bool)
    {C h : ℝ} (hC : 1 ≤ C) (hν : Prefix ν C h) (hg : rate μ < h) :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ P ∂environment μ,
      HolderDensity (law v ν diff P) α ∧ HasInterval (law v ν diff P).support :=
  Estimates.density (@model_estimates _ _ _ _ _ _ _ hμ v diff) hμ hC hν hg

theorem full_threshold (hμ : Multiplier μ) (v : D ↪ ℝ) (diff : Bool) :
    ∀ᵐ P ∂environment μ,
      (HasInterval (range (project v diff P)) ↔ rate μ < Real.log (Fintype.card D)) ∧
      (HasInterval (fair v diff P).support ↔ rate μ < Real.log (Fintype.card D)) ∧
      (Regular (fair v diff P) ↔ rate μ < Real.log (Fintype.card D)) ∧
      (Real.log (Fintype.card D) ≤ rate μ → volume (range (project v diff P)) = 0) :=
  Estimates.full (@model_estimates _ _ _ _ _ _ _ hμ v diff) hμ

theorem iid_threshold (hμ : Multiplier μ) (v : D ↪ ℝ) (diff : Bool)
    (τ : Measure D) [IsProbabilityMeasure τ] {d : D} (hm : ∀ a, τ.real {a} ≤ τ.real {d}) :
    ∀ᵐ P ∂environment μ,
      (BoundedDensity (law v (iid τ) diff P) ↔ rate μ < -Real.log (τ.real {d})) ∧
      (Regular (law v (iid τ) diff P) ↔ rate μ < -Real.log (τ.real {d})) :=
  Estimates.iid_threshold (@model_estimates _ _ _ _ _ _ _ hμ v diff) hμ τ hm

variable {θ : ℝ}

/-- The binary threshold in both weight conventions with powered-uniform multipliers. -/
theorem binary_threshold (hθ : 0 < θ) (diff : Bool) :
    ∀ᵐ P ∂environment (arratia θ),
      (HasInterval (range (project binary diff P)) ↔ 1 / Real.log 2 < θ) ∧
      Sharp (fair binary diff P) θ ∧
      (θ ≤ 1 / Real.log 2 → volume (range (project binary diff P)) = 0) := by
  filter_upwards [full_threshold (arratia_multiplier hθ) binary diff] with P hP
  have hg : rate (arratia θ) < Real.log (Fintype.card (Fin 2)) ↔ 1 / Real.log 2 < θ := by
    simpa using binary_gap hθ
  exact ⟨hP.1.trans hg, ⟨hP.2.2.1.trans hg,hP.2.1.trans hg⟩,
    fun h ↦ hP.2.2.2 (le_of_not_gt (mt hg.mp h.not_gt))⟩

/-- The subset-sum model with the first unit weight removed. -/
theorem poisson_points (hθ : 0 < θ) :
    ∀ᵐ Y ∂iid (arratia θ), Sharp (fair binary false (shift (path Y))) θ ∧
      (θ ≤ 1 / Real.log 2 →
        volume (range (project binary false (shift (path Y)))) = 0) :=
  Estimates.points (@model_estimates _ _ _ _ _ _ _ (arratia_multiplier hθ) binary false) hθ

variable {D' : Type*} [Fintype D'] [Nonempty D'] [MeasurableSpace D'] [MeasurableSingletonClass D']
    {μ' : Measure ℝ} [IsProbabilityMeasure μ']
    {ν' : Measure (ℕ → D')} [IsProbabilityMeasure ν']

/-- C08, direction theorem with a common positive exponent. -/
theorem sums (hμ : Multiplier μ) (hμ' : Multiplier μ')
    (v : D ↪ ℝ) (v' : D' ↪ ℝ) (diff diff' : Bool)
    {C h C' h' : ℝ} (hC : 1 ≤ C) (hν : Prefix ν C h) (hh : 0 < h)
    (hC' : 1 ≤ C') (hν' : Prefix ν' C' h') (hh' : 0 < h')
    (hgap : 1 < h / rate μ + h' / rate μ') :
    ∃ α : ℝ, 0 < α ∧ ∀ᵐ z ∂(environment μ).prod (environment μ'), ∀ t : ℝ, t ≠ 0 →
      HolderDensity (scaled (law v ν diff z.1) (law v' ν' diff' z.2) t) α ∧
      HasInterval ((fun w : ℝ × ℝ ↦ w.1 + t*w.2) ''
        ((law v ν diff z.1).support ×ˢ (law v' ν' diff' z.2).support)) :=
  Estimates.sums (@model_estimates _ _ _ _ _ _ _ hμ v diff) (@model_estimates _ _ _ _ _ _ _ hμ' v' diff') hμ hμ'
    hC hν hh hC' hν' hh' hgap

end BeyondBox.ProductDensity
