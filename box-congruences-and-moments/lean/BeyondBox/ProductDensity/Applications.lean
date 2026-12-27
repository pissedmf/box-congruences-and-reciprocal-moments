module

public import BeyondBox.ProductDensity.Model
public import BeyondBox.ProductDensity.Scale
public import BeyondBox.ProductDensity.Threshold

/-!
# Sharp thresholds for full images and iid digits
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set BeyondBox.RandomOscillation
open scoped Classical

namespace BeyondBox.ProductDensity

theorem HasInterval.mono {s t : Set ℝ} (h : HasInterval s) (hst : s ⊆ t) : HasInterval t := by
  obtain ⟨a,b,hab,hi⟩ := h
  exact ⟨a,b,hab,hi.trans hst⟩

variable {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {v : D ↪ ℝ} {diff : Bool}

/-- At the heaviest atom the strict inequality is necessary and sufficient. -/
theorem Estimates.iid_threshold (e : Estimates μ v diff) (hμ : Multiplier μ)
    (τ : Measure D) [IsProbabilityMeasure τ] {d : D} (hm : ∀ a, τ.real {a} ≤ τ.real {d}) :
    ∀ᵐ P ∂environment μ,
      (BoundedDensity (law v (iid τ) diff P) ↔ rate μ < -Real.log (τ.real {d})) ∧
      ((∃ α : ℝ, 0 < α ∧ HolderDensity (law v (iid τ) diff P) α) ↔
        rate μ < -Real.log (τ.real {d})) := by
  by_cases hg : rate μ < -Real.log (τ.real {d})
  · obtain ⟨α,hα,hd⟩ := e.density hμ le_rfl (iid_prefix (max_mass_pos hm) hm) hg
    filter_upwards [hd,ae_compact_support hμ v (iid τ) diff] with P hP hc
    exact ⟨iff_of_true (hP.1.bounded hc) hg,iff_of_true ⟨α,hα,hP.1⟩ hg⟩
  filter_upwards [iid_critical_no_density hμ v diff τ hm (le_of_not_gt hg)] with P hP
  exact ⟨iff_of_false hP.1 hg, iff_of_false (fun ⟨α,_,hd⟩ ↦ hP.2 α hd) hg⟩

variable [Nonempty D]

/-- The full image, the uniform support, and a regular density all have the same
sharp threshold. At equality even the full image is null. -/
theorem Estimates.full (e : Estimates μ v diff) (hμ : Multiplier μ) :
    ∀ᵐ P ∂environment μ,
      (HasInterval (range (project v diff P)) ↔ rate μ < Real.log (Fintype.card D)) ∧
      (HasInterval (law v (iid (uniformDigits D)) diff P).support ↔
        rate μ < Real.log (Fintype.card D)) ∧
      ((∃ α : ℝ, 0 < α ∧ HolderDensity (law v (iid (uniformDigits D)) diff P) α) ↔
        rate μ < Real.log (Fintype.card D)) ∧
      (Real.log (Fintype.card D) ≤ rate μ → volume (range (project v diff P)) = 0) := by
  by_cases hg : rate μ < Real.log (Fintype.card D)
  · obtain ⟨α,hα,hd⟩ := e.density hμ le_rfl (uniform_prefix (D := D)) hg
    filter_upwards [hd,hμ.summable] with P hP hs
    exact ⟨iff_of_true (hP.2.mono (support_law_subset v diff _ hs)) hg, iff_of_true hP.2 hg,
      iff_of_true ⟨α,hα,hP.1⟩ hg, fun h ↦ False.elim (hg.not_ge h)⟩
  filter_upwards [critical_null hμ v diff (le_of_not_gt hg), hμ.summable] with P hP hs
  have hni : ¬ HasInterval (law v (iid (uniformDigits D)) diff P).support :=
    fun hi ↦ hP.2 (hi.mono (support_law_subset v diff _ hs))
  exact ⟨iff_of_false hP.2 hg, iff_of_false hni hg,
    iff_of_false (fun ⟨_,_,hd⟩ ↦ hni hd.interval) hg, fun _ ↦ hP.1⟩

end BeyondBox.ProductDensity
