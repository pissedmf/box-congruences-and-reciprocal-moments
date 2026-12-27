module

public import BeyondBox.BilliardLaw.Basic

/-!
# Positive nonincreasing tolerance sequences
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

structure Tolerances (τ : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < τ i
  bound : ∀ i, τ i ≤ 1 / 100
  anti : Antitone τ

def scaleMass (τ : ℕ → ℝ) (i : ℕ) := τ i * density (max 2 i) ^ 2

theorem Tolerances.mass_pos {τ : ℕ → ℝ} (ht : Tolerances τ) (i : ℕ) :
    0 < scaleMass τ i :=
  mul_pos (ht.pos i) (sq_pos_of_pos (density_pos (le_max_left _ _)))

theorem Tolerances.mass_anti {τ : ℕ → ℝ} (ht : Tolerances τ) : Antitone (scaleMass τ) := by
  intro i j hij
  exact mul_le_mul (ht.anti hij) (pow_le_pow_left₀ (density_pos (le_max_left _ _)).le
    (density_anti (le_max_left _ _) (max_le_max le_rfl hij)) _) (sq_nonneg _) (ht.pos i).le

theorem scaleMass_eq (τ : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i) :
    scaleMass τ i = τ i * density i ^ 2 := by rw [scaleMass, max_eq_right hi]

def decay : ℝ := (√2)⁻¹

theorem decay_pos : 0 < decay := by unfold decay; positivity

theorem decay_lt : decay < 1 := by
  unfold decay
  have hs : 1 < √(2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact inv_lt_one_of_one_lt₀ hs

theorem decay_small {t : ℝ} {k : ℕ} (h : X k * t < √(X k)) : t ≤ decay ^ k := by
  have ht := sqrt_pos_of_pos (X_pos k)
  unfold decay
  have he : (√2) ^ k = √(X k) := by
    have hpow : ((√2) ^ k) ^ 2 = X k := by
      rw [← pow_mul, mul_comm k, pow_mul, sq_sqrt (by norm_num)]
      rfl
    nlinarith [Real.sq_sqrt (X_pos k).le, ht, show 0 ≤ (√2) ^ k by positivity]
  rw [inv_pow,he,← one_div,le_div_iff₀ ht]
  refine le_of_mul_le_mul_right ?_ ht
  rw [one_mul, mul_assoc, ← sq, sq_sqrt (X_pos k).le, mul_comm]
  exact h.le

end BeyondBox.BilliardLaw
