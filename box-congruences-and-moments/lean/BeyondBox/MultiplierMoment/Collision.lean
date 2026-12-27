module

public import BeyondBox.MultiplierMoment.Arithmetic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Weighted multiplicative orthogonality
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open DirichletCharacter
open scoped ComplexConjugate

variable {α : Type*} {s : Finset α} {q : ℕ}

theorem cs_norm (s : Finset α) (g : α → ℂ) :
    ‖∑ i ∈ s, g i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖g i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => ‖g i‖))

theorem cs_weighted (g : α → ℂ) (w : α → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, g i‖ ^ 2 ≤ (∑ i ∈ s, (w i)⁻¹) * ∑ i ∈ s, w i * ‖g i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i hi => (inv_pos.mpr (hw i hi)).le)
    (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _)) ?_
  intro i hi
  rw [inv_mul_cancel_left₀ (hw i hi).ne']

theorem ortho_conj [NeZero q] (x y : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, conj (χ x) * χ y =
      if IsUnit x ∧ x = y then (q.totient : ℂ) else 0 := by
  by_cases h : IsUnit x
  · simp only [h, true_and, char_conj _ _ h]
    exact sum_char_inv_mul_char_eq ℂ h y
  simp [h, MulChar.map_nonunit _ h]

theorem residue_squares [NeZero q] (C : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ x : ZMod q, conj (χ x) * C x‖ ^ 2) =
      (q.totient : ℝ) * ∑ x : ZMod q with IsUnit x, ‖C x‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have he (z : ℂ) : (‖z‖ : ℂ)^2 = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp only [he, map_sum, map_mul, starRingEnd_self_apply]
  have h1 (χ : DirichletCharacter ℂ q) :
      (∑ x, conj (χ x) * C x) * ∑ y, χ y * conj (C y) =
        ∑ x, ∑ y, conj (χ x) * χ y * (C x * conj (C y)) := by
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [h1]
  rw [sum_comm, sum_filter, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [← sum_mul, ortho_conj]
  by_cases h : IsUnit x
  · simp [h, ite_mul]
  simp [h]

/-- Weighted collision estimate. A row bound is required only on units. -/
theorem compressed_moment [NeZero q] (s : Finset α) (v : α → ZMod q)
    (g : α → ℂ) (w : α → ℝ) (hw : ∀ i ∈ s, 0 < w i) {B : ℝ} (hb : 0 ≤ B)
    (hrow : ∀ z : ZMod q, IsUnit z →
      ∑ i ∈ s with v i = z, (w i)⁻¹ ≤ B) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ i ∈ s, conj (χ (v i)) * g i‖ ^ 2) ≤
      (q.totient : ℝ) * (B * ∑ i ∈ s, w i * ‖g i‖ ^ 2) := by
  let C (z : ZMod q) := ∑ i ∈ s with v i = z, g i
  have he (χ : DirichletCharacter ℂ q) :
      (∑ i ∈ s, conj (χ (v i)) * g i) = ∑ z : ZMod q, conj (χ z) * C z := by
    rw [← sum_fiberwise_of_maps_to (g := v) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun z _ => ?_
    unfold C
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he]
  rw [residue_squares]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (b := ∑ z : ZMod q with IsUnit z,
      B * ∑ i ∈ s with v i = z, w i * ‖g i‖ ^ 2) ?_ ?_
  · refine sum_le_sum fun z hz => ?_
    refine (cs_weighted g w (s := s.filter (fun i => v i = z))
      (fun i hi => hw i (mem_filter.mp hi).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (hrow z (mem_filter.mp hz).2)
      (sum_nonneg fun i hi => mul_nonneg (hw i (mem_filter.mp hi).1).le (sq_nonneg _))
  rw [← mul_sum, ← sum_fiberwise_of_maps_to (s := s) (g := v) (t := univ) (fun _ _ => mem_univ _)
    (fun i => w i * ‖g i‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun i hi => mul_nonneg (hw i (mem_filter.mp hi).1).le (sq_nonneg _))) hb

end BeyondBox.MultiplierMoment
