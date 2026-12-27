module

public import BeyondBox.SiftTuples.Factors

/-!
# Discarding the small changes of measure above the local cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] {p C : ℕ}

theorem weight_gap (hp : Nat.Prime p) :
    0 ≤ goodWeight p - unitWeight p ∧ goodWeight p - unitWeight p ≤ 4 / (p : ℝ) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hz : (0:ℝ) < p := by linarith
  have hd : (0:ℝ) < (p:ℝ) - 1 := by linarith
  have h : goodWeight p - unitWeight p = p / ((p:ℝ)-1)^2 := by
    rw [goodWeight, unitWeight]
    field_simp
    ring
  rw [h]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hz]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') (by linarith : (0:ℝ) ≤ 3*(p:ℝ)-2)]

theorem unit_failure (hp : Nat.Prime p) (n : ℕ) :
    1 - (1 - 1 / (p:ℝ)) ^ n ≤ n / (p:ℝ) := by
  have hu := prime_rate hp
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right
      (pow_le_one₀ (sub_nonneg.mpr hu.2) (sub_le_self _ hu.1) (n := n)) hu.1
    rw [pow_succ, Nat.cast_succ, add_div]
    linarith

private theorem binary_tilt {X : Type*} [Fintype X] [Zero X]
    (m : X → ℝ) (hm : ∑ x, m x = 1) (hm₀ : ∀ x, 0 ≤ m x)
    {u v F : ℝ} (hu : u ≤ v) (hF : 1 ≤ F)
    (h : (∑ x, (if x = 0 then u else v) * m x) = F) :
    (∑ x, |(if x = 0 then u else v) * m x / F - m x|) ≤
      2 * ((v-u) * (1 - m 0)) := by
  have h0 : m 0 ≤ 1 := (single_le_sum (fun x _ => hm₀ x) (mem_univ _)).trans_eq hm
  have hgap : F-u = (v-u) * (1 - m 0) := by
    rw [binary_expectation u v m hm] at h
    linarith
  have hv : u ≤ F := by
    rw [← sub_nonneg, hgap]
    exact mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h0)
  have hr (x : X) : |(if x = 0 then u else v) * m x / F - m x| ≤
      ((if x = 0 then u else v) * m x - u * m x) + (F-u) * m x := by
    have hf : 0 < F := zero_lt_one.trans_le hF
    have hd (t : ℝ) : t / F - m x = (t - F * m x) / F := by field_simp
    rw [hd, abs_div, abs_of_pos hf]
    refine (div_le_self (abs_nonneg _) hF).trans ?_
    have hux : u ≤ (if x = 0 then u else v) := by split <;> simp [hu]
    rw [abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right hux (hm₀ x),
      mul_le_mul_of_nonneg_right hv (hm₀ x)]
  refine (sum_le_sum (s := univ) fun x _ => hr x).trans_eq ?_
  rw [sum_add_distrib, sum_sub_distrib, h, ← mul_sum, ← mul_sum, hm, hgap]
  linarith

/-- The probability of any positive exponent and the change in local weight
are both small. Their product gives a summable error. -/
theorem regular_tilt_error [Nonempty ι] (hp : Nat.Prime p) (hc : 0 < C) :
    (∑ y : ι → Fin (C+1), |tilted .regular p C y - column p C y|) ≤
      8 * Fintype.card ι / (p:ℝ)^2 := by
  have h := binary_tilt (fun y : ι → Fin (C+1) => column p C y) (column_sum _ _)
    (column_nonneg hp) (sub_nonneg.mp (weight_gap hp).1)
    (regularFactor_ge_one hp (Fintype.card ι)) (local_expectation hp hc .regular)
  rw [zero_column p hc] at h
  have hn : 0 ≤ 1 - (1 - 1 / (p:ℝ)) ^ Fintype.card ι :=
    sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (prime_rate hp).2)
      (sub_le_self _ (prime_rate hp).1))
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (weight_gap hp).2 (unit_failure hp (Fintype.card ι)) hn
      (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem modulus_tilt (hp : Nat.Prime p) (y : ι → Fin (C+1)) :
    tilted .modulus p C y = column p C y := by
  rw [tilted, localWeight, seriesFactor, mul_div_cancel_left₀ _ (goodWeight_pos hp).ne']

end BeyondBox.SiftTuples
