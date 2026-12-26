module

public import BeyondBox.Arc.Progression

/-!
# A power saving for every multiple throughout the rational window
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

variable {α u l : ℝ}

open Filter Sieve

variable {X A c δ : ℝ}

structure Window (X δ : ℝ) (r : ℚ) : Prop where
  left : X * exp (δ*log X) ≤ r.den
  right : (r.den:ℝ) * exp (δ*log X) ≤ X^2

variable (w : Window X δ r)
include w

theorem Window.first (hx : 0 < X) : X^2 / r.den ≤ exp ((1-δ)*log X) := by
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  rw [show (1-δ)*log X = log X - δ * log X by ring,exp_sub,exp_log hx]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) w.left).trans_eq
    (by field_simp)

theorem Window.second (hx : 0 < X) : (r.den:ℝ)/X ≤ exp ((1-δ)*log X) := by
  rw [show (1-δ)*log X = log X - δ * log X by ring,exp_sub,exp_log hx,
    div_le_div_iff₀ hx (exp_pos _),← sq]
  exact w.right

theorem Window.progressions {B : ℝ} (hx : 1 ≤ X) (hd : δ ≤ 1) (ha : 0 ≤ A) (hc : 0 ≤ c)
    (hb : 0 ≤ B) (hB : B ≤ A * X^2) (hl : 0 ≤ l) (h₁ : l ≤ 1) (hc' : l ≤ c/X) (u : ℝ) :
    Distribution (hits r u l ⌊B⌋₊) (B*l) ((4+3*A+c)*exp ((1-δ)*log X)) := by
  have hX := zero_lt_one.trans_le hx
  have ht : 3*B / r.den ≤ 3*A * exp ((1-δ)*log X) := by
    refine (div_le_div_of_nonneg_right (show 3*B ≤ 3*A*X^2 by linarith)
      (Nat.cast_nonneg r.den)).trans ?_
    rw [mul_div_assoc (3*A)]
    exact mul_le_mul_of_nonneg_left (w.first hX) (by positivity)
  have hu : r.den*l ≤ c * exp ((1-δ)*log X) := by
    refine (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg r.den)).trans ?_
    rw [← mul_div_assoc,mul_comm,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (w.second hX) hc
  have he : 1 ≤ exp ((1-δ)*log X) := one_le_exp (mul_nonneg (sub_nonneg.mpr hd) (log_nonneg hx))
  intro d h
  exact (progression r u hb hl h₁ d h).trans (by linarith)

theorem Window.distributed (hx : 1 < X) (hd : δ ≤ 1)
    (ha : 0 ≤ A) (hc : 0 ≤ c) (hs : c ≤ X) (u : ℝ) :
    Size.uniform (hits r u (c/X) ⌊A*X^2⌋₊) (clock X) δ (4+3*A+c+A*c) := by
  have hX := zero_lt_one.trans hx
  unfold Size.uniform
  rw [recover hx,show L (clock X) = log X by rw [L,clock,mul_div_cancel₀ _ (by norm_num),
    exp_log (log_pos hx)]]
  refine ⟨A*X^2*(c/X),by positivity,?_,?_⟩
  · rw [show A*X^2*(c/X) = A*c*X by field_simp]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hX.le
  intro d hp
  exact (w.progressions hx.le hd ha hc (by positivity) le_rfl (by positivity)
    ((div_le_one hX).mpr hs) le_rfl u d hp).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (exp_pos _).le)

end Arc

end BeyondBox.Pairs
