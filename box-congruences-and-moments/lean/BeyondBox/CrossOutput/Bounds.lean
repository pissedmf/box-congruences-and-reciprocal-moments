module

public import BeyondBox.CrossOutput.Constants

/-!
# Uniform growth of the cubic throughout the numerator window
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossOutput

private theorem error_bound {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : b ≤ a) (hA : 4*|A| * b ≤ a) (hB : 4*|B| * b ≤ a) :
    a^3/2 ≤ a^3+A*a*b^2+B*b^3 ∧ a^3+A*a*b^2+B*b^3 ≤ 2*a^3 := by
  have h₁ : 4 * |A*a*b^2| ≤ a^3 := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (sq_nonneg b)]
    calc
      _ = (4*|A| * b)*(a*b) := by ring
      _ ≤ a*(a*a) := mul_le_mul hA (mul_le_mul_of_nonneg_left hle ha) (by positivity) ha
      _ = _ := by ring
  have h₂ : 4 * |B*b^3| ≤ a^3 := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg hb 3)]
    calc
      _ = (4*|B| * b)*b^2 := by ring
      _ ≤ a*a^2 := mul_le_mul hB (pow_le_pow_left₀ hb hle _) (by positivity) ha
      _ = _ := by ring
  constructor
  · linarith only [h₁,h₂,neg_le_abs (A*a*b^2),neg_le_abs (B*b^3)]
  · linarith only [h₁,h₂,le_abs_self (A*a*b^2),le_abs_self (B*b^3),pow_nonneg ha 3]

variable {A B : ℤ} {P : ℕ} {s : Scale} {z : Triple} {x : Row}

theorem G_bounds (good : Good A B P s z) (box : InBox (K A B) s x) :
    (K A B)^3 * s.H^3 / 2 ≤ (G A B z x : ℝ) ∧
    (G A B z x : ℝ) ≤ 16 * (K A B)^3 * s.H^3 := by
  have hb := b_upper good box
  have hH := H_pos s
  have hK := K_pos A B
  have hu (v : ℝ) (hv : 0 ≤ v) (h : v * 8 ≤ K A B) :
      v * (b z x : ℝ) ≤ x.1 :=
    (mul_le_mul_of_nonneg_left hb hv).trans ((by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h hH.le : v * (8 * s.H) ≤ K A B * s.H).trans box.a)

  have h₀ := hu 1 zero_le_one (by unfold K; linarith [abs_nonneg (A:ℝ),abs_nonneg (B:ℝ)])
  rw [one_mul] at h₀
  have h₁ := hu (4*|(A:ℝ)|) (by positivity)
    (by unfold K; linarith [abs_nonneg (B:ℝ)])
  have h₂ := hu (4*|(B:ℝ)|) (by positivity)
    (by unfold K; linarith [abs_nonneg (A:ℝ)])
  have he := error_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) h₀ h₁ h₂
  unfold G binary
  push_cast
  constructor
  · rw [← mul_pow]
    exact le_trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) box.a 3) (by norm_num)) he.1
  refine he.2.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) box.alt.le 3) (by norm_num)).trans_eq ?_)
  ring

theorem G_upper (good : Good A B P s z) (box : InBox (K A B) s x) :
    (G A B z x : ℝ) ≤ 16 * (K A B)^3 * s.H^3 := (G_bounds good box).2

theorem G_pos (good : Good A B P s z) (box : InBox (K A B) s x) : 0 < G A B z x := by
  have hK := K_pos A B
  have hH := H_pos s
  exact_mod_cast (show 0 < (G A B z x:ℝ) from lt_of_lt_of_le (by positivity) (G_bounds good box).1)

end BeyondBox.CrossOutput
