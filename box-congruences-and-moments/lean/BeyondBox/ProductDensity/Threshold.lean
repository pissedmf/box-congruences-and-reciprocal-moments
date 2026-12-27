module

public import BeyondBox.ProductDensity.Converse
public import BeyondBox.ProductDensity.Prefix
public import BeyondBox.ProductDensity.Infimum

/-!
# Sharp obstruction for iid multipliers, including equality
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter BeyondBox.RandomOscillation
open scoped Classical

namespace BeyondBox.ProductDensity

variable {D : Type*} [Fintype D] {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Multiplier.envelope_zero (h : Multiplier μ) {s : ℝ} (hs : s ≤ rate μ) :
    ∀ᵐ P ∂environment μ, envelope s P = 0 :=
  ae_envelope_zero h.positive h.ac h.integrable hs

theorem critical_null (h : Multiplier μ) (v : D ↪ ℝ) (diff : Bool) [Nonempty D]
    (hs : Real.log (Fintype.card D) ≤ rate μ) :
    ∀ᵐ P ∂environment μ, volume (range (project v diff P)) = 0 ∧
      ¬ HasInterval (range (project v diff P)) := by
  filter_upwards [h.summable, h.envelope_zero hs] with P hP he
  have hh := null_range v diff hP he
  exact ⟨hh, no_interval_of_null hh⟩

variable [MeasurableSpace D] [MeasurableSingletonClass D]

theorem critical_no_density (h : Multiplier μ) (v : D ↪ ℝ) (diff : Bool)
    (ν : Measure (ℕ → D)) [IsProbabilityMeasure ν] {s : ℝ} (hs : s ≤ rate μ)
    (hw : ∀ k : ℕ, ∃ w : Fin k → D, Real.exp (-s*k) ≤ ν.real (cyl k w)) :
    ∀ᵐ P ∂environment μ, ¬ BoundedDensity (law v ν diff P) ∧
      ∀ α, ¬ HolderDensity (law v ν diff P) α := by
  filter_upwards [h.summable, h.envelope_zero hs] with P hP he
  have hn := no_bounded_density v diff ν hP he hw
  exact ⟨hn, fun _ hd ↦ hn (hd.bounded (compact_support_law v diff ν hP))⟩

omit [MeasurableSingletonClass D] in
theorem max_mass_pos {τ : Measure D} [IsProbabilityMeasure τ] {p : ℝ}
    (hp : ∀ d, τ.real {d} ≤ p) : 0 < p := by
  by_contra! h
  have h₀ : ∀ d, τ {d} = 0 := fun d ↦
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (((hp d).trans h).antisymm measureReal_nonneg)
  have hz := measure_iUnion_null h₀
  have hu : (⋃ d : D, ({d} : Set D)) = univ :=
    iUnion_eq_univ_iff.mpr fun d ↦ ⟨d,rfl⟩
  rw [hu, measure_univ] at hz
  exact one_ne_zero hz

theorem iid_critical_no_density (h : Multiplier μ) (v : D ↪ ℝ) (diff : Bool)
    (τ : Measure D) [IsProbabilityMeasure τ] {d : D}
    (hm : ∀ a, τ.real {a} ≤ τ.real {d}) (hs : -Real.log (τ.real {d}) ≤ rate μ) :
    ∀ᵐ P ∂environment μ, ¬ BoundedDensity (law v (iid τ) diff P) ∧
      ∀ α, ¬ HolderDensity (law v (iid τ) diff P) α :=
  critical_no_density h v diff (iid τ) hs (heavy_words (d := d) (max_mass_pos hm) rfl)

end BeyondBox.ProductDensity
