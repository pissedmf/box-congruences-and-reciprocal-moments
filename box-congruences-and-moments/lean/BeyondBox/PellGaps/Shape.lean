module

public import BeyondBox.PellGaps.Lift
public import BeyondBox.PellGaps.Approx
public import Mathlib.Tactic.GCongr

/-!
# A common factorization for the general and divisible-unit constructions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

/-- The integer to split is four times the product of the two scaled coordinates. -/
structure Shape where
  P : Orbit
  a : ℤ
  b : ℤ
  ha : 0 < a
  hb : 0 < b
  hy : b ∣ P.u.y

namespace Shape
variable (F : Shape)

def q (k : ℕ) : ℤ := 4 * F.a * F.P.X k * (F.P.Y k / F.b)

theorem dvd_Y {k : ℕ} (hk : Odd k) : F.b ∣ F.P.Y k := by
  have hh := F.P.Y_dvd hk 1
  rw [mul_one, F.P.Y_one] at hh
  exact F.hy.trans hh

theorem q_mul {k : ℕ} (hk : Odd k) : F.q k * F.b = 4 * F.a * F.P.X k * F.P.Y k := by
  rw [q, mul_assoc, Int.ediv_mul_cancel (F.dvd_Y hk)]

theorem q_large {k : ℕ} (hk : Odd k) : F.P.E ^ k ≤ F.q k := by
  have hy : F.b ≤ F.P.Y k := Int.le_of_dvd (F.P.Y_pos hk.pos) (F.dvd_Y hk)
  have hm : 2 * F.P.X k ≤ F.q k := by
    apply le_of_mul_le_mul_right _ F.hb
    rw [F.q_mul hk]
    have hx := F.P.X_pos k
    have ha : 1 ≤ F.a := F.ha
    have hb := F.hb
    calc
      _ ≤ 4 * 1 * F.P.X k * F.b := by nlinarith [mul_pos hx hb]
      _ ≤ _ := by gcongr
  exact (F.P.power_le_X k).trans (by exact_mod_cast hm)

theorem q_pos {k : ℕ} (hk : Odd k) : 0 < F.q k :=
  Int.cast_pos.mp ((pow_pos F.P.E_pos k).trans_le (F.q_large hk))

theorem q_small {k : ℕ} (hk : Odd k) :
    (F.q k : ℝ) ≤ 4 * F.a * F.P.E ^ (2*k) := by
  have ha := Int.cast_pos (R := ℝ) |>.mpr F.ha
  have hx := Int.cast_pos (R := ℝ) |>.mpr (F.P.X_pos k)
  have hb : F.q k ≤ 4 * F.a * F.P.X k * F.P.Y k := by
    rw [← F.q_mul hk]
    exact le_mul_of_one_le_right (F.q_pos hk).le F.hb
  have hm := Int.cast_le (R := ℝ) |>.mpr hb
  push_cast at hm
  refine hm.trans ?_
  rw [mul_comm 2 k, pow_mul, sq, ← mul_assoc]
  have hy : (F.P.Y k : ℝ) ≤ F.P.E ^ k := (Int.cast_le.mpr (F.P.Y_lt_X k).le).trans
    (F.P.X_le_power _)
  have := F.P.E_pos
  have := F.P.X_le_power k
  have hy' : 0 < (F.P.Y k : ℝ) := Int.cast_pos.mpr (F.P.Y_pos hk.pos)
  gcongr

end Shape

/-- A quadratic coefficient equipped with one of the two explicit Pell families. -/
structure Model extends Shape where
  Q : Quad
  T : ℝ
  hT : 0 < T
  approx : ∀ k : ℕ, Odd k →
    ∃ p : ℤ, |Q.α * toShape.q k - p| * toShape.q k ≤ T

def generalShape (Q : Quad) (P : Orbit) : Shape := ⟨P,Q.A,1,Q.pos,one_pos,one_dvd _⟩

def generalModel (Q : Quad) {P : Orbit} (hd : P.d = Q.D) : Model where
  toShape := generalShape Q P
  Q := Q
  T := (Q.A : ℝ) / Q.S
  hT := div_pos Q.A_pos Q.S_pos
  approx := by
    intro k _
    obtain ⟨p,hp⟩ := Q.double_error hd k
    refine ⟨p, ?_⟩
    simp only [generalShape, Shape.q, Int.ediv_one]
    rw [hp, Q.S_orbit hd]
    push_cast
    have hc := mul_le_mul_of_nonneg_left (P.product_error k) Q.A_pos.le
    rw [← mul_div_assoc, mul_one] at hc
    linarith

end BeyondBox.PellGaps
