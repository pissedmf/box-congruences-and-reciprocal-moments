module

public import BeyondBox.SymmetricCover.TernaryPoint

/-!
# The branch divisor has Haar measure zero
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Measure Filter
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [IsAddRightInvariant μ]

theorem padic_point (x : ℤ_[p]) : μ {x} = 0 := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hp))
  filter_upwards with n
  rw [← padic_residue_mass μ x n]
  exact measureReal_mono (singleton_subset_iff.mpr (by simp [ball]))

theorem square_fibre_null {a : ℤ_[p]} (ha : a ≠ 0) (b : ℤ_[p]) :
    μ {x | a * x ^ 2 = b} = 0 := by
  by_cases h : ∃ t, a * t ^ 2 = b
  · obtain ⟨t, rfl⟩ := h
    have hs : {x | a * x ^ 2 = a * t ^ 2} ⊆ ({t} : Set ℤ_[p]) ∪ {-t} := by
      intro x hx
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ ha hx)
    exact measure_mono_null hs (measure_union_null (padic_point μ t) (padic_point μ (-t)))
  · have e : {x | a * x ^ 2 = b} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx => h ⟨x, hx⟩
    rw [e, measure_empty]

theorem branch_null {a : ℤ_[p]} (ha : a ≠ 0) (b : ℤ_[p]) :
    ∀ᵐ z : ℤ_[p] × ℤ_[p] ∂μ.prod μ, a * z.1 ^ 2 ≠ b * z.2 ^ 2 := by
  have hm : MeasurableSet {z : ℤ_[p] × ℤ_[p] | a * z.1 ^ 2 = b * z.2 ^ 2} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  rw [ae_iff]
  simp only [not_not]
  rw [prod_apply_symm hm]
  simp [square_fibre_null μ ha]

theorem unbranched_ae :
    ∀ᵐ z : ℤ_[p] × ℤ_[p] ∂μ.prod μ, z.1 ^ 2 - z.2 ^ 2 ≠ 0 ∧
      resolvent (z.1 ^ 2 - z.2 ^ 2) z.2 ≠ 0 := by
  filter_upwards [branch_null μ (a := 1) one_ne_zero 1,
    branch_null μ (a := 4) (by norm_num) 31] with z h₁ h₂
  rw [res_eq]
  exact ⟨sub_ne_zero.mpr (by simpa only [one_mul] using h₁), sub_ne_zero.mpr h₂⟩

open scoped PadicBorel

theorem ternary_integral
    (ν : Measure ℤ_[3]) [IsProbabilityMeasure ν] [IsAddRightInvariant ν]
    (L : CubicTheory (3 : ℤ_[3])) :
    (∫⁻ z, modelWeight (q := 3) L oddQuad z ∂ν.prod ν) = ENNReal.ofReal rawThree := by
  rw [← (ternary_table_integral ν).eq]
  apply lintegral_congr_ae
  filter_upwards [unbranched_ae ν] with z hz
  exact ternary_model L hz.1 hz.2

end BeyondBox.SymmetricCover
