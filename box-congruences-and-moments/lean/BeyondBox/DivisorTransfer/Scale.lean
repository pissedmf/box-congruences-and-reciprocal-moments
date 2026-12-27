module

public import BeyondBox.DivisorTransfer.Moment
public import BeyondBox.DivisorTransfer.Strips

/-!
# Balancing the moment and the cost of translation
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- Size of the optimal translation window. -/
def scale (q r : ℕ) := (q:ℝ) ^ (1 / (2*(r:ℝ)+2))

theorem scale_one (q r : ℕ) [NeZero q] : 1 ≤ scale q r :=
  one_le_rpow (Nat.one_le_cast.mpr (NeZero.pos q)) (by positivity)

theorem scale_pow (q r : ℕ) : scale q r ^ (2*r+2) = (q:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [one_div,inv_mul_cancel₀ (by positivity), Real.rpow_one]

theorem balance {U V Q s : ℝ} (hr : Z^(2*r+2) = Q)
    (hs : 0 < s) (h : U*V = Q*s^2) :
    (Z/s)^2*(U*V)*(Z*s)^(2*r) = Q^2*(s^2)^r := by
  rw [h,mul_pow (Z:ℝ) s,pow_mul s,← hr,pow_add]
  field_simp

theorem overshoot {U V Q s : ℝ} (hr : Z^(2*r+2) = Q) (hr' : 0 < r)
    (hq : 0 < Q) (hs : 0 < s) (h : U*V = Q*s^2) (hl : 1 ≤ L) :
    Q^2*L*(s^2)^r < (Z/s)^2*(U*V)*(2*L*(Z*s))^(2*r) := by
  have hL : L < (2*L)^(2*r) := by
    exact lt_of_lt_of_le (by linarith : L < 2*L)
      (le_self_pow₀ (by linarith) (by omega))
  rw [mul_pow (2*L),show (Z/s)^2*(U*V)*((2*L)^(2*r)*(Z*s)^(2*r)) =
    (Z/s)^2*(U*V)*(Z*s)^(2*r)*(2*L)^(2*r) by ring, balance hr hs h]
  rw [mul_right_comm (Q^2) L]
  exact mul_lt_mul_of_pos_left hL (by positivity)

end BeyondBox.DivisorTransfer
