module

public import BeyondBox.DivisorTransfer.Stairs

/-!
# Inductive estimate for the whole and unfinished rectangles
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- At depth k, the last term pays for the unfinished cells. -/
def cost (k : ℕ) (Z P : ℝ) : ℝ :=
  ((k:ℝ)+1)*(2^k + Z*√P) + P/2^k

theorem cost_one (k : ℕ) (hz : 0 ≤ Z) (hp : 0 ≤ H) :
    1 + Z*√H ≤ cost k Z H := by
  have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  exact le_trans (add_le_add h (le_refl (Z*√H))) (le_trans
    (le_mul_of_one_le_left (by positivity) (by simp : (1:ℝ) ≤ k+1))
    (le_add_of_nonneg_right (by positivity)))

theorem cost_step (k : ℕ) (hz : 0 ≤ Z) (hd : 0 ≤ D) (hh : 0 ≤ H)
    (he : 2*(D+H) = K) :
    1 + Z*√H + cost k Z D + cost k Z H ≤ cost (k+1) Z K := by
  have hk : 0 ≤ K := by linarith
  have h : √D + √H ≤ √K := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), sq_sqrt hk]
    nlinarith [sq_sqrt hd,sq_sqrt hh,sq_nonneg (√D-√H)]
  have h₁ : 1 + Z*√H ≤ 2^(k+1) + Z*√K := by
    exact add_le_add (one_le_pow₀ (by norm_num))
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) hz)
  have h₂ := mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ ((k:ℝ)+1)*Z)
  have h₃ : D/2^k + H/2^k = K/2^(k+1) := by
    rw [← add_div,← he,pow_succ]
    field_simp
  unfold cost
  push_cast
  rw [pow_succ] at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem cost_mono (k : ℕ) (hz : 0 ≤ Z) (h : D ≤ H) :
    cost k Z D ≤ cost k Z H := by
  unfold cost
  gcongr

end BeyondBox.DivisorTransfer
