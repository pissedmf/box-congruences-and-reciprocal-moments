module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Poisson splitting by a finite multinomial expansion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open ProbabilityTheory MeasureTheory
open scoped NNReal Nat

variable {ι : Type*} [Fintype ι]

def counts (w : ι → ℝ≥0) : Measure (ι → ℕ) := Measure.pi (fun i => poissonMeasure (w i))

instance (w : ι → ℝ≥0) : IsProbabilityMeasure (counts w) := by
  unfold counts
  infer_instance

def occupancy (n : ℕ) : Set (ι → ℕ) := {v | ∑ i, v i = n}

theorem counts_atom (w : ι → ℝ≥0) (v : ι → ℕ) :
    (counts w).real {v} = Real.exp (-∑ i, (w i:ℝ)) *
      (∏ i, (w i:ℝ)^v i) / ∏ i, ((v i)!:ℝ) := by
  rw [counts, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, poissonMeasure_real_singleton, prod_div_distrib,
    prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]

theorem counts_slice (w : ι → ℝ≥0) (a : ι → ℂ) (n : ℕ) :
    (∫ v in occupancy n, ∏ i, a i ^ v i ∂counts w) =
      (Real.exp (-∑ i, (w i:ℝ)) : ℂ) * (∑ i, (w i:ℂ) * a i)^n / ((n)! : ℂ) := by
  have he : occupancy (ι := ι) n = ↑(piAntidiag (univ : Finset ι) n) := by
    ext v
    simp [occupancy]
  rw [he, setIntegral_finset _ IntegrableOn.finset, sum_pow_eq_sum_piAntidiag,
    mul_sum, sum_div]
  refine sum_congr rfl fun v hv => ?_
  have hv' := (mem_piAntidiag.mp hv).1
  have hq : (∏ i, ((v i)!:ℂ)) * (Nat.multinomial univ v : ℂ) = (n)! := by
    exact_mod_cast (Nat.multinomial_spec univ v).trans (congrArg Nat.factorial hv')
  have hp : (∏ i, ((v i)!:ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : ((n)!:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Complex.real_smul, counts_atom]
  push_cast
  simp only [mul_pow, prod_mul_distrib]
  field_simp
  rw [← hq]
  ring

theorem occupancy_mass (w : ι → ℝ≥0) (n : ℕ) :
    (counts w).real (occupancy n) =
      (poissonMeasure (∑ i, w i)).real {n} := by
  have h := counts_slice w (fun _ => 1) n
  simp only [one_pow, prod_const_one, setIntegral_const, Complex.real_smul, mul_one] at h
  rw [poissonMeasure_real_singleton]
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

theorem norm_counts_slice (w : ι → ℝ≥0) (a : ι → ℂ) (n : ℕ) {D : ℝ}
    (ha : ‖∑ i, (w i:ℂ) * a i‖ ≤ (∑ i, (w i:ℝ)) * D) :
    ‖∫ v in occupancy n, ∏ i, a i ^ v i ∂counts w‖ ≤
      (counts w).real (occupancy n) * D^n := by
  rw [counts_slice, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), norm_pow, Complex.norm_natCast, occupancy_mass,
    poissonMeasure_real_singleton, NNReal.coe_sum]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ha n) (Real.exp_pos _).le) (by positivity)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end BeyondBox.DivisorPoisson
