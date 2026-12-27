module

public import BeyondBox.LocalTitchmarsh.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Outer intervals, volume scales and the extra modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Real

variable {ι : Type*} [Fintype ι] {Q : ℕ} {M α : ι → ℝ} {I : ι → Segment} {D : ℝ}

def scale (Q : ℕ) (M : ι → ℝ) := Q * ∏ i, M i

/-- The interval widths are real lengths. No endpoint rounding is performed here. -/
structure Sizes (Q : ℕ) (M α : ι → ℝ) (I : ι → Segment) (D : ℝ) : Prop where
  modulus : 0 < Q
  positive : ∀ i, 0 < M i
  exponent : ∀ i, 0 < α i ∧ α i ≤ 1/2
  growth : ∀ i, log (scale Q M) ^ α i ≤ log (M i)
  left : ∀ i, M i ≤ (I i).lo
  right : ∀ i, (I i).hi ≤ 2 * M i
  long : ∀ i, M i * log (scale Q M) ^ (-D) ≤ (I i).width

namespace Sizes

variable (h : Sizes Q M α I D)
include h

theorem scale_pos : 0 < scale Q M :=
  mul_pos (Nat.cast_pos.mpr h.modulus) (prod_pos fun i _ => h.positive i)

theorem volume_pos (hl : 0 < log (scale Q M)) : 0 < realVolume I :=
  prod_pos fun i _ => (mul_pos (h.positive i) (rpow_pos_of_pos hl _)).trans_le (h.long i)

theorem width_upper (i : ι) : (I i).width ≤ M i := by
  unfold Segment.width
  linarith only [h.left i, h.right i]

theorem volume_upper : (Q:ℝ) * realVolume I ≤ scale Q M :=
  mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun i _ => (I i).width_nonneg) (fun i _ => h.width_upper i))
    (Nat.cast_nonneg Q)

theorem volume_lower (hl : 0 < log (scale Q M)) :
    scale Q M ≤ Q * realVolume I * log (scale Q M) ^ (Fintype.card ι * D) := by
  let L := log (scale Q M)
  have he (i) : M i ≤ (I i).width * L ^ D := by
    have ht := h.long i
    rw [rpow_neg hl.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hl _)] at ht
    exact ht
  have hh := prod_le_prod₀ (s := univ) (fun i _ => (h.positive i).le) (fun i _ => he i)
  rw [prod_mul_distrib, prod_const, card_univ] at hh
  rw [mul_assoc, mul_comm (Fintype.card ι : ℝ), rpow_mul hl.le, rpow_natCast]
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg Q)

theorem side_bounds (t : ambient Q I) (i : ι) :
    M i ≤ (t.val (some i) : ℝ) ∧ (t.val (some i) : ℝ) ≤ 2 * M i := by
  obtain ⟨ha, hb⟩ := ((ambient_mem _).mp t.prop).2 i
  change (if (I i).leftOpen then (I i).lo < (t.val (some i) : ℝ)
    else (I i).lo ≤ (t.val (some i) : ℝ)) at ha
  change (if (I i).rightOpen then (t.val (some i) : ℝ) < (I i).hi
    else (t.val (some i) : ℝ) ≤ (I i).hi) at hb
  split at ha <;> split at hb <;> constructor <;> linarith [h.left i, h.right i]

theorem value_bounds (t : ambient Q I) :
    scale Q M ≤ ((∏ i, t.val i : ℕ) : ℝ) ∧
      ((∏ i, t.val i : ℕ) : ℝ) ≤ 2 ^ (Fintype.card ι + 1) * scale Q M := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp ((ambient_mem _).mp t.prop).1
  have ha : (t.val none : ℝ) ≤ 2 * Q := by exact_mod_cast hu.le
  rw [Fintype.prod_option, Nat.cast_mul, Nat.cast_prod, scale]
  constructor
  · exact mul_le_mul (Nat.cast_le.mpr hl)
      (prod_le_prod₀ (fun i _ => (h.positive i).le) (fun i _ => (h.side_bounds t i).1))
      (prod_nonneg fun i _ => (h.positive i).le) (Nat.cast_nonneg _)
  · refine (mul_le_mul ha (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun i _ => (h.side_bounds t i).2)) (prod_nonneg fun _ _ => Nat.cast_nonneg _)
      (by positivity)).trans_eq ?_
    rw [prod_mul_distrib, prod_const, card_univ, pow_succ]
    ring

end Sizes

end BeyondBox.LocalTitchmarsh
