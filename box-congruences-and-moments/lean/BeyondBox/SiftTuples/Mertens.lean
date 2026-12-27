module

public import BeyondBox.SiftTuples.Sieve
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Localising a Mertens product to complete prime bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

/-- A Mertens product estimate at logarithmic argument t.
Here C is the limiting constant and R bounds the error term. -/
def MertensAt (P : Finset ℕ) (C R t : ℝ) : Prop :=
  |t * (∏ p ∈ P, (1 - 1 / (p:ℝ))) - C| ≤ R / t

theorem dyadic_mertens {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    {C R t : ℝ} (hC : 0 < C) (ht : 0 < t) (hr : R/t ≤ C/2)
    (hP : MertensAt P C R t) (hQ : MertensAt Q C R (2*t)) :
    |2 * (∏ p ∈ Q \ P, (1 - 1 / (p:ℝ))) - 1| ≤ (3*R/C) / t := by
  let d (p : ℕ) := 1 - 1 / (p:ℝ)
  let u := t * ∏ p ∈ P, d p
  let v := 2*t * ∏ p ∈ Q, d p
  have hup : |u - C| ≤ R/t := hP
  have hvp : |v - C| ≤ R/t/2 := by
    rw [div_div, mul_comm t 2]
    exact hQ
  have hu : C/2 ≤ u := by linarith [(abs_le.mp hup).1]
  have hv : |v-u| ≤ 3/2 * (R/t) := by
    have h₀ := abs_le.mp hup
    have h₁ := abs_le.mp hvp
    rw [abs_le]
    constructor <;> linarith
  have he : u * (2 * (∏ p ∈ Q \ P, d p) - 1) = v-u := by
    unfold v u
    rw [← prod_sdiff hPQ]
    ring
  have hu₀ : 0 < u := by linarith
  rw [← he, abs_mul, abs_of_pos hu₀] at hv
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < C/2)).mp ?_
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (hv.trans_eq ?_)
  field_simp

/-- Uniform saving from a large sieve cutoff divided by a small one. -/
theorem ratio_mertens {P Q : Finset ℕ} {C R t u : ℝ}
    (hC : 0 < C) (ht : 0 < t) (hu : 0 < u) (hr : R/t ≤ C/2) (hr' : R/u ≤ C/2)
    (hP : MertensAt P C R t) (hQ : MertensAt Q C R u) :
    2 * (∏ p ∈ Q, (1 - 1 / (p:ℝ))) / (∏ p ∈ P, (1 - 1 / (p:ℝ))) ≤ 6*t/u := by
  obtain ⟨hp, _⟩ := abs_le.mp hP
  obtain ⟨_, hq⟩ := abs_le.mp hQ
  have hx : 0 < ∏ p ∈ P, (1 - 1 / (p:ℝ)) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le h]
  rw [div_le_div_iff₀ hx hu]
  linarith

end BeyondBox.SiftTuples
