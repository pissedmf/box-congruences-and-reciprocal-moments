module

public import BeyondBox.ProductDensity.Products
public import BeyondBox.ProductDensity.Balance

/-!
# Stationary criterion for vanishing weighted tail infima
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set BeyondBox.RandomOscillation
open scoped Classical

namespace BeyondBox.ProductDensity

theorem tailSize_shift (Y : ℕ → ℝ) (k : ℕ) :
    tailSize (path Y) (k+1) = |Y 0| * tailSize (path (shift Y)) k := by
  simp only [tailSize, ← Nat.add_assoc, path_shift, abs_mul, tsum_mul_left]

theorem envelope_shift (s : ℝ) {Y : ℕ → ℝ} (hY : 0 < Y 0) :
    envelope s (path Y) ≤ Real.exp (s + Real.log (Y 0)) * envelope s (path (shift Y)) := by
  apply (div_le_iff₀' (Real.exp_pos _)).mp
  apply le_ciInf
  intro k
  apply (div_le_iff₀' (Real.exp_pos _)).mpr
  refine (envelope_le s (path Y) (k+1)).trans (le_of_eq ?_)
  rw [tailSize_shift, abs_of_pos hY, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
    Real.exp_add, Real.exp_add, Real.exp_log hY]
  ring

variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

theorem shift_preserving : MeasurePreserving shift (iid ρ) (iid ρ) where
  measurable := measurable_shift
  map_eq := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ρ) Nat.succ_injective

theorem independent_shift : IndepFun shift (fun Y ↦ Y 0) (iid ρ) := by
  have hi : iIndepFun (fun i : ℕ ↦ fun Y : ℕ → ℝ ↦ Y i) (iid ρ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have h := hi.indepFun_set (Ioi 0) {0} (by simp [Set.disjoint_singleton_right])
    (fun i ↦ measurable_pi_apply i)
  let g (z : Ioi (0:ℕ) → ℝ) := fun i : ℕ ↦ z ⟨i+1, Nat.succ_pos i⟩
  let f (z : ({0} : Set ℕ) → ℝ) := z ⟨0, rfl⟩
  exact h.comp (show Measurable g by unfold g; fun_prop)
    (show Measurable f by unfold f; fun_prop)

/-- The key conclusion at and below the critical rate. No variance assumption is used. -/
theorem ae_envelope_zero {s : ℝ} (hp : ∀ᵐ u ∂ρ, 0 < u) (hac : ρ ≪ volume)
    (hint : Integrable Real.log ρ) (hs : s ≤ -(∫ u, Real.log u ∂ρ)) :
    ∀ᵐ P ∂((iid ρ).map path), envelope s P = 0 := by
  let Y (ω : ℕ → ℝ) := s + Real.log (ω 0)
  have hmp : MeasurePreserving (fun ω ↦ ω 0) (iid ρ) ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) 0
  have hi : Integrable Y (iid ρ) := (integrable_const _).add (hmp.integrable_comp_of_integrable hint)
  have hm : (∫ ω, Y ω ∂iid ρ) ≤ 0 := by
    unfold Y
    rw [integral_add (integrable_const _) (show Integrable (fun ω ↦ Real.log (ω 0)) (iid ρ) from
      hmp.integrable_comp_of_integrable hint),
      integral_const, probReal_univ, one_smul]
    have he : (∫ ω, Real.log (ω 0) ∂iid ρ) = ∫ u, Real.log u ∂ρ := by
      calc
        _ = ∫ u, Real.log u ∂((iid ρ).map (fun ω ↦ ω 0)) :=
          (integral_map hmp.measurable.aemeasurable Real.measurable_log.aestronglyMeasurable).symm
        _ = _ := by rw [hmp.map_eq]
    linarith
  have hn : ∀ᵐ ω ∂iid ρ, Y ω ≠ 0 := by
    have hne : ∀ᵐ u ∂ρ, u ≠ Real.exp (-s) := by
      rw [ae_iff]
      simpa using hac (measure_singleton (μ := volume) (Real.exp (-s)))
    filter_upwards [hmp.quasiMeasurePreserving.ae hp, hmp.quasiMeasurePreserving.ae hne]
      with ω hω h'
    intro hz
    unfold Y at hz
    apply h'
    rw [← show Real.log (ω 0) = -s by linarith, Real.exp_log hω]
  rw [ae_map_iff measurable_path.aemeasurable
    (measurableSet_eq_fun (measurable_envelope s) measurable_const)]
  have hx : Measurable (fun ω ↦ envelope s (path ω)) := (measurable_envelope _).comp measurable_path
  refine stationary_zero shift_preserving hx hi hm hn ?_ ?_
  · exact independent_shift.comp hx (show Measurable (fun u ↦ s + Real.log u) by fun_prop)
  · filter_upwards [hmp.quasiMeasurePreserving.ae hp] with ω hω
    exact ⟨envelope_nonneg _ _, envelope_shift _ hω⟩

end BeyondBox.ProductDensity
