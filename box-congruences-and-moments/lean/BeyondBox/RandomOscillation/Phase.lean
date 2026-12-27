module

public import BeyondBox.RandomOscillation.Rebuild
public import BeyondBox.RandomOscillation.Series
public import BeyondBox.RandomOscillation.Decay

/-!
# Interior Fourier coefficients and conditional saving at a fixed frequency vector
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped Topology

variable {l m : ℕ} {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]

def coeff (y X : ℕ → ℝ) (j : ℕ) (i : Fin l) : ℝ :=
  path y j * X (slot j i.succ)

/-- The first position in each block is deterministic. -/
def blockFactor (y X : ℕ → ℝ) (j : ℕ) (w : Fin l → ℝ) :=
  wave (-(path y j * X (slot j (0 : Fin (l+1))))) *
    wave (-(∑ i, coeff y X j i * w i))

lemma measurable_factor (y X : ℕ → ℝ) (j : ℕ) : Measurable (blockFactor (l := l) y X j) :=
  (show Continuous (blockFactor (l := l) y X j) by unfold blockFactor; fun_prop).measurable

lemma norm_factor (y X : ℕ → ℝ) (j : ℕ) (w : Fin l → ℝ) :
    ‖blockFactor y X j w‖ = 1 := by simp [blockFactor]

lemma factor_eq (y X : ℕ → ℝ) (j : ℕ) (w : ℕ → Fin l → ℝ) :
    blockFactor y X j (w j) =
      wave (-(∑ i ∈ range (l+1), rebuild y w ((l+1)*j + i) * X ((l+1)*j + i))) := by
  have he (i : Fin (l+1)) : (l+1)*j + i.val = slot j i := add_comm _ _
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [he, rebuild_slot]
  rw [Fin.sum_univ_succ, neg_add, wave_add]
  simp only [inside, Fin.cases_zero, Fin.cases_succ, mul_one, blockFactor]
  apply congrArg (_ * ·)
  apply congrArg wave
  apply congrArg Neg.neg
  apply sum_congr rfl
  intro i _
  unfold coeff
  ring

lemma prefix_factor (y X : ℕ → ℝ) (n : ℕ) (w : ℕ → Fin l → ℝ) :
    (∏ j ∈ range n, blockFactor y X j (w j)) =
      wave (-(∑ k ∈ range ((l+1)*n), rebuild y w k * X k)) := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    rw [prod_range_succ, ih, factor_eq, Nat.mul_succ,
      sum_range_add (fun k => rebuild y w k * X k) ((l+1)*n) (l+1), neg_add, wave_add]

lemma average_factor (y X : ℕ → ℝ) (j : ℕ) (μ : Measure (Fin l → ℝ)) :
    ‖∫ w, blockFactor y X j w ∂μ‖ = ‖osc μ (coeff y X j)‖ := by
  unfold blockFactor osc
  rw [integral_const_mul, norm_mul, norm_wave, one_mul]

/-- Integrate the full digit phase before taking absolute values. The
conditional average factors on every finite prefix and the remaining tail
contributes at most one in the limit. -/
theorem phase_bound (v : D ↪ ℝ) (dif : Bool) (w : Fin m → ℕ → D) (ξ : Fin m → ℝ)
    (y : ℕ → ℝ) (κ : ℕ → Measure (Fin l → ℝ)) [∀ j, IsProbabilityMeasure (κ j)]
    (hP : ∀ᵐ P ∂(Measure.infinitePi κ).map (rebuild y), Summable P) (J : ℕ) :
    ‖∫ P, ∏ i, wave (-(project v dif P (w i) * ξ i))
        ∂(Measure.infinitePi κ).map (rebuild y)‖ ≤
        ∏ j : Fin J, ‖osc (κ j.val) (coeff y (scalar v dif w ξ) j.val)‖ := by
  let H := fun P => ∏ i, wave (-(project v dif P (w i) * ξ i))
  have hH : Measurable H := by
    apply Finset.measurable_prod
    intro i _
    have hp := (measurable_project_uncurry v dif).of_uncurry_right (y := w i)
    exact continuous_wave.measurable.comp ((hp.mul measurable_const).neg)
  let X := scalar v dif w ξ
  have hlim : ∀ᵐ W ∂Measure.infinitePi κ, Tendsto
      (fun n => ∏ j ∈ range n, blockFactor y X j (W j)) atTop (𝓝 (H (rebuild y W))) := by
    filter_upwards [ae_of_ae_map measurable_rebuild.of_uncurry_left.aemeasurable hP] with W hw
    have hn : Tendsto (fun n : ℕ => (l+1)*n) atTop atTop :=
      tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) tendsto_id
    simp_rw [prefix_factor]
    exact (phase_limit hw v dif w ξ).comp hn
  change ‖∫ P, H P ∂(Measure.infinitePi κ).map (rebuild y)‖ ≤ _
  rw [integral_map measurable_rebuild.of_uncurry_left.aemeasurable hH.aestronglyMeasurable]
  have h := norm_integral_tail (H := fun W => H (rebuild y W))
    (measurable_factor y X) (fun j W => (norm_factor y X j W).le) hlim J
  simp_rw [average_factor] at h
  exact h

end BeyondBox.RandomOscillation
