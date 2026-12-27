module

public import BeyondBox.ProductDensity.Applications
public import BeyondBox.ProductDensity.Arratia

/-!
# The binary model of Arratia
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set BeyondBox.RandomOscillation
open scoped Classical

namespace BeyondBox.ProductDensity

/-- The uniform digit law at a fixed weight sequence. -/
abbrev fair {D : Type*} [Fintype D] [Nonempty D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (v : D ↪ ℝ) (diff : Bool) := law v (iid (uniformDigits D)) diff

def binary : Fin 2 ↪ ℝ :=
  ⟨fun i ↦ i.val, fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩

def Regular (μ : Measure ℝ) : Prop := ∃ α : ℝ, 0 < α ∧ HolderDensity μ α

/-- Both assertions use the same strict threshold. -/
def Sharp (μ : Measure ℝ) (θ : ℝ) : Prop :=
  (Regular μ ↔ 1 / Real.log 2 < θ) ∧ (HasInterval μ.support ↔ 1 / Real.log 2 < θ)

variable {θ : ℝ}

private theorem null_shift (Y : ℕ → ℝ)
    (hn : volume (range (project binary false (path (shift Y)))) = 0) :
    volume (range (project binary false (shift (path Y)))) = 0 := by
  have hd : DifferentiableOn ℝ (fun x : ℝ ↦ Y 0 * x)
      (range (project binary false (path (shift Y)))) := by fun_prop
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hd hn)
  rintro _ ⟨d,rfl⟩
  exact ⟨_,mem_range_self d,(project_shift binary Y d).symm⟩

/-- Deleting the unit weight gives subset sums of the product points themselves. -/
theorem Estimates.points (e : Estimates (arratia θ) binary false) (hθ : 0 < θ) :
    ∀ᵐ Y ∂iid (arratia θ), Sharp (fair binary false (shift (path Y))) θ ∧
      (θ ≤ 1 / Real.log 2 →
        volume (range (project binary false (shift (path Y)))) = 0) := by
  have hμ := arratia_multiplier hθ
  have hp := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ arratia θ) 0).quasiMeasurePreserving.ae
    hμ.positive
  have hf := ae_of_ae_map measurable_path.aemeasurable (e.full hμ)
  have hs := ae_of_ae_map measurable_path.aemeasurable hμ.summable
  have hg : rate (arratia θ) < Real.log (Fintype.card (Fin 2)) ↔ 1 / Real.log 2 < θ := by
    simpa using binary_gap hθ
  filter_upwards [hp, hs, shift_preserving.quasiMeasurePreserving.ae hf] with Y hY hsum h
  by_cases ht : 1 / Real.log 2 < θ
  · obtain ⟨α,hα,hd⟩ := h.2.2.1.mpr (hg.mpr ht)
    have hr : HolderDensity (law binary (iid (uniformDigits (Fin 2))) false (shift (path Y))) α :=
      by rw [law_shift]; exact hd.rescale hY
    exact ⟨⟨iff_of_true ⟨α,hα,hr⟩ ht, iff_of_true hr.interval ht⟩,
      fun h' ↦ False.elim (ht.not_ge h')⟩
  have hn := null_shift Y (h.2.2.2 (le_of_not_gt (mt hg.mp ht)))
  have hni : ¬ HasInterval (law binary (iid (uniformDigits (Fin 2))) false
      (shift (path Y))).support := by
    intro hi
    exact no_interval_of_null hn (hi.mono (support_law_subset _ _ _
      ((summable_nat_add_iff 1).mpr hsum)))
  exact ⟨⟨iff_of_false (fun ⟨_,_,hd⟩ ↦ hni hd.interval) ht, iff_of_false hni ht⟩,
    fun _ ↦ hn⟩

end BeyondBox.ProductDensity
