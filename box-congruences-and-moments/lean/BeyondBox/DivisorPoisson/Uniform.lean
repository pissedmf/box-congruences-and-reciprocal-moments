module

public import BeyondBox.DivisorProfile.Base

/-!
# Divisibility probabilities at a uniform integer cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory

theorem measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s t : Set Ω} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

theorem measureReal_dvd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {Y : Ω → ℕ} (_hYm : Measurable Y)
    (hY : ∀ᵐ ω ∂μ, Y ω ∈ Icc 1 N)
    (h : ∀ n ∈ Icc 1 N, μ.real {ω | Y ω = n} = (N:ℝ)⁻¹)
    {d : ℕ} (hd : 0 < d) :
    μ.real {ω | d ∣ Y ω} ≤ (d:ℝ)⁻¹ := by
  let A (j : ℕ) : Set Ω := {ω | Y ω = d*j}
  have ha : {ω | d ∣ Y ω} ≤ᵐ[μ] ⋃ j ∈ Icc 1 (N/d), A j := by
    filter_upwards [hY] with ω hω hω'
    change d ∣ Y ω at hω'
    obtain ⟨j,hj⟩ := hω'
    obtain ⟨hl,hu⟩ := mem_Icc.mp hω
    rw [hj] at hl hu
    have hj' : 1 ≤ j := Nat.pos_of_ne_zero (by intro hj0; simp [hj0] at hl)
    apply Set.mem_biUnion (x := j) (mem_Icc.mpr
      ⟨hj', (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])⟩)
    exact hj
  have hb (j : ℕ) (hj : j ∈ Icc 1 (N/d)) : μ.real (A j) = (N:ℝ)⁻¹ := by
    apply h
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos hd hl, by
      rw [Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hu⟩
  refine (measureReal_mono_ae ha).trans ((measureReal_biUnion_finset_le _ A).trans ?_)
  rw [sum_congr rfl hb, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  by_cases hN : N = 0
  · simp only [hN, Nat.zero_div, Nat.cast_zero, zero_mul]; positivity
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.div_mul_le_self N d

end BeyondBox.DivisorPoisson
