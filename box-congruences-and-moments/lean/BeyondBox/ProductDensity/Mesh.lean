module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite meshes and the conditional tail estimate
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.ProductDensity

/-- Choose one point in each occupied cell. This also works on a disconnected parameter set. -/
theorem finite_mesh (s : Set ℝ) (A n : ℕ) (hs : ∀ x ∈ s, |x| ≤ A) :
    ∃ p : Finset ℝ, (∀ y ∈ p, y ∈ s) ∧ p.card ≤ (2 * A + 1) * 8 ^ n ∧
      ∀ x ∈ s, ∃ y ∈ p, |x - y| ≤ (8 : ℝ)⁻¹ ^ n := by
  let c (x : ℝ) := ⌊(x + A) * 8 ^ n⌋₊
  let g (k : ℕ) : ℝ := if h : ∃ x ∈ s, c x = k then h.choose else 0
  let u := Finset.range ((2 * A + 1) * 8 ^ n)
  refine ⟨(u.image g).filter (· ∈ s), fun _ h ↦ (Finset.mem_filter.mp h).2, ?_, ?_⟩
  · exact (Finset.card_filter_le ..).trans
      (Finset.card_image_le.trans (le_of_eq (Finset.card_range _)))
  intro x hx
  have h₁ := abs_le.mp (hs x hx)
  have hp : 0 < (8 : ℝ) ^ n := by positivity
  have hm : c x ∈ u := by
    have hle : ((c x : ℕ) : ℝ) ≤ (x + A) * 8 ^ n := Nat.floor_le
      (mul_nonneg (by linarith) hp.le)
    have hlt : (c x : ℝ) < (2 * (A : ℝ) + 1) * 8 ^ n := hle.trans_lt
      (mul_lt_mul_of_pos_right (by linarith) hp)
    exact Finset.mem_range.mpr (by exact_mod_cast hlt)
  have hg : g (c x) ∈ s ∧ c (g (c x)) = c x := by
    have h : ∃ y ∈ s, c y = c x := ⟨x, hx, rfl⟩
    simpa only [g, dite_eq_left h] using h.choose_spec
  refine ⟨g (c x), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hm, hg.1⟩, ?_⟩
  let y := g (c x)
  have h₂ := abs_le.mp (hs y hg.1)
  have hxl : (c x : ℝ) ≤ (x + A) * 8 ^ n := Nat.floor_le
    (mul_nonneg (by linarith) hp.le)
  have hyl : (c y : ℝ) ≤ (y + A) * 8 ^ n := Nat.floor_le
    (mul_nonneg (by linarith) hp.le)
  have hxu : (x + A) * 8 ^ n < (c x : ℝ) + 1 := Nat.lt_floor_add_one _
  have hyu : (y + A) * 8 ^ n < (c y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcy : c y = c x := hg.2
  rw [hcy] at hyl hyu
  change |x - y| ≤ _
  rw [inv_pow, ← one_div, le_div_iff₀ hp, show |x-y| * 8 ^ n = |(x-y) * 8 ^ n| by
    rw [abs_mul, abs_of_pos hp], abs_le]
  constructor <;> linarith

/-- At a single mesh point we can spend one power of the radius in Markov's inequality. -/
theorem moment_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m n : ℕ} {F : Ω → ℂ} (hint : Integrable (fun ω ↦ ‖F ω‖ ^ m) μ)
    (hmom : ∫ ω, ‖F ω‖ ^ m ∂μ ≤ ((2 : ℝ) ^ n)⁻¹ ^ 8) :
    μ.real {ω | ((2 : ℝ) ^ n)⁻¹ ≤ ‖F ω‖ ^ m} ≤ ((2 : ℝ) ^ n)⁻¹ ^ 7 := by
  have h' := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun _ ↦
    pow_nonneg (norm_nonneg _) _) hint (((2 : ℝ) ^ n)⁻¹)
  apply le_of_mul_le_mul_left _ (show 0 < ((2 : ℝ) ^ n)⁻¹ by positivity)
  rw [← pow_succ']
  exact h'.trans hmom

/-- The same tail estimate suffices for one space variable and a second direction variable. -/
theorem ae_small_mesh {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : ℕ} {C : ℕ} {S : ℕ → Finset ι} {F : ℕ → ι → Ω → ℂ}
    (hcard : ∀ n, (S n).card ≤ C * 64 ^ n)
    (hmom : ∀ᶠ n in atTop, ∀ i ∈ S n,
      Integrable (fun ω ↦ ‖F n i ω‖ ^ m) μ ∧
      (∫ ω, ‖F n i ω‖ ^ m ∂μ) ≤ ((2 : ℝ) ^ n)⁻¹ ^ 8) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ i ∈ S n, ‖F n i ω‖ ^ m < ((2 : ℝ) ^ n)⁻¹ := by
  let E (n : ℕ) (i : ι) := {ω | ((2 : ℝ) ^ n)⁻¹ ≤ ‖F n i ω‖ ^ m}
  let B (n : ℕ) := ⋃ i ∈ S n, E n i
  have hs : Summable (fun n ↦ μ.real (B n)) := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_two.mul_left (C : ℝ)) ?_
    filter_upwards [hmom] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    calc
      _ ≤ ∑ i ∈ S n, μ.real (E n i) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ S n, ((2 : ℝ) ^ n)⁻¹ ^ 7 :=
        Finset.sum_le_sum fun i hi ↦ moment_tail (hn i hi).1 (hn i hi).2
      _ = ((S n).card : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ 7 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (64 : ℝ) ^ n) * ((2 : ℝ) ^ n)⁻¹ ^ 7 := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard n) (by positivity)
      _ = (C : ℝ) * (1 / 2) ^ n := by
        rw [← inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, mul_assoc, ← mul_pow]
        norm_num
  have hb : (∑' n, μ (B n)) ≠ ⊤ := by
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      hs.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hb] with ω hω
  filter_upwards [hω] with n hn
  exact fun i hi ↦ lt_of_not_ge fun h ↦ hn (mem_iUnion₂.mpr ⟨i, hi, h⟩)

end BeyondBox.ProductDensity
