module

public import BeyondBox.CrossBase.Main

/-!
# Choice of the numerator window and twist scale
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossOutput

def K (A B : ℤ) : ℝ := 32 * (|(A:ℝ)| + |(B:ℝ)| + 1)

def c (A B : ℤ) : ℝ := (32 * (K A B)^3)⁻¹

def δ (A B : ℤ) : ℝ := (K A B)^3 * c A B / 128

theorem K_large (A B : ℤ) : 4 ≤ K A B := by
  unfold K
  linarith [abs_nonneg (A:ℝ),abs_nonneg (B:ℝ)]

theorem one_le_K (A B : ℤ) : 1 ≤ K A B := by linarith [K_large A B]

theorem K_pos (A B : ℤ) : 0 < K A B := zero_lt_one.trans_le (one_le_K A B)

theorem c_pos (A B : ℤ) : 0 < c A B := by
  have := K_pos A B
  unfold c
  positivity

theorem δ_pos (A B : ℤ) : 0 < δ A B := by
  have hK := K_pos A B
  have hc := c_pos A B
  unfold δ
  positivity

variable {A B : ℤ} {P : ℕ} {s : Scale} {z : Triple} {x : Row} {L : ℝ}

theorem H_pos (s : Scale) : 0 < s.H := pow_pos (zero_lt_one.trans_le s.start) _

theorem J_pos (s : Scale) : 0 < s.J := (pow_pos (zero_lt_one.trans_le s.start) _).trans_le s.j

theorem W_pos (s : Scale) : 0 < s.W := (pow_pos (zero_lt_one.trans_le s.start) _).trans_le s.w

theorem R_pos (s : Scale) : 0 < s.R := (pow_pos (zero_lt_one.trans_le s.start) _).trans_le s.r

theorem u_pos (box : InBox L s x) : 0 < x.2 :=
  Nat.cast_pos.mp ((W_pos s).trans_le box.u)

theorem b_pos (good : Good A B P s z) (box : InBox L s x) : 0 < b z x :=
  Nat.mul_pos (Nat.pos_of_ne_zero good.jfree.ne_zero) (pow_pos (u_pos box) _)

theorem b_upper (good : Good A B P s z) (box : InBox L s x) :
    (b z x : ℝ) ≤ 8 * s.H := by
  rw [b,Nat.cast_mul,Nat.cast_pow]
  have hW := W_pos s
  have hJ := J_pos s
  refine (mul_le_mul good.jlt.le (pow_le_pow_left₀ (Nat.cast_nonneg _) box.ult.le 2)
    (by positivity) (by positivity)).trans_eq ?_
  rw [Scale.H,← s.denominator]
  ring

end BeyondBox.CrossOutput
