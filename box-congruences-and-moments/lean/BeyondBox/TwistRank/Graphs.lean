module

public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Square classes on curves with two linear projections
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.TwistRank

/-- A reduced rational-function square relating two squarefree polynomials
is constant. In chart coordinates the polynomials have been chosen with
infinity unbranched. -/
theorem square_ratio_constant {K : Type*} [Field K] (F G u v : K[X])
    (hF : Squarefree F) (hG : Squarefree G) (huv : IsCoprime u v)
    (h : F * u ^ 2 = G * v ^ 2) :
    ∃ a : K, a ≠ 0 ∧ G = C (a ^ 2) * F := by
  have hu : IsUnit u := by
    apply hG
    rw [← pow_two]
    apply (huv.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right
    rw [← h]
    exact dvd_mul_left _ _
  have hv : IsUnit v := by
    apply hF
    rw [← pow_two]
    apply (huv.symm.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right
    rw [h]
    exact dvd_mul_left _ _
  obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp hu
  obtain ⟨b, hb, rfl⟩ := Polynomial.isUnit_iff.mp hv
  refine ⟨a / b, div_ne_zero ha.ne_zero hb.ne_zero, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hv.ne_zero)
  rw [← h]
  calc
    F * C a ^ 2 = C (a ^ 2) * F := by rw [map_pow, mul_comm]
    _ = C ((a / b) ^ 2 * b ^ 2) * F := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hb.ne_zero)]
    _ = _ := by rw [map_mul, map_pow C b]; ring

end BeyondBox.TwistRank
