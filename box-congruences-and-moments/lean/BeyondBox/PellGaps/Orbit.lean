module

public import BeyondBox.PellGaps.Norm
public import Mathlib.NumberTheory.Pell

/-!
# The two real embeddings of a positive Pell orbit
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Pell Pell.Solution₁

structure Orbit where
  d : ℤ
  u : Solution₁ d
  hx : 1 < u.x
  hy : 0 < u.y

namespace Orbit
variable (P : Orbit)

def X (n : ℕ) : ℤ := (P.u ^ n).x
def Y (n : ℕ) : ℤ := (P.u ^ n).y
def s : ℝ := Real.sqrt P.d
def E : ℝ := P.u.x + P.s * P.u.y

theorem d_pos : 0 < P.d := d_pos_of_one_lt_x P.hx
theorem d_nonsquare : ¬IsSquare P.d := d_nonsquare_of_one_lt_x P.hx

theorem s_pos : 0 < P.s := Real.sqrt_pos.mpr (Int.cast_pos.mpr P.d_pos)
theorem s_sq : P.s ^ 2 = P.d := Real.sq_sqrt ((Int.cast_pos.mpr P.d_pos).le)
theorem one_le_s : 1 ≤ P.s := by
  have hd : (1 : ℝ) ≤ P.d := by exact_mod_cast (show 1 ≤ P.d from P.d_pos)
  nlinarith [P.s_pos, P.s_sq]

theorem two_lt_E : 2 < P.E := by
  have hx' : 2 ≤ (P.u.x : ℝ) := by exact_mod_cast (show 2 ≤ P.u.x by have := P.hx; omega)
  exact lt_add_of_le_of_pos hx' (mul_pos P.s_pos (Int.cast_pos.mpr P.hy))

theorem one_lt_E : 1 < P.E := lt_trans (by norm_num) P.two_lt_E
theorem E_pos : 0 < P.E := zero_lt_one.trans P.one_lt_E

@[simp] theorem X_zero : P.X 0 = 1 := by simp [X]
@[simp] theorem Y_zero : P.Y 0 = 0 := by simp [Y]
@[simp] theorem X_one : P.X 1 = P.u.x := by simp [X]
@[simp] theorem Y_one : P.Y 1 = P.u.y := by simp [Y]

theorem X_pos (n : ℕ) : 0 < P.X n := x_pow_pos (zero_lt_one.trans P.hx) n

theorem Y_pos {n : ℕ} (hn : 0 < n) : 0 < P.Y n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact y_pow_succ_pos (zero_lt_one.trans P.hx) P.hy m

theorem Y_nonneg (n : ℕ) : 0 ≤ P.Y n := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  · exact (P.Y_pos h).le

theorem pell (n : ℕ) : P.X n ^ 2 - P.d * P.Y n ^ 2 = 1 := (P.u ^ n).prop

theorem Y_lt_X (n : ℕ) : P.Y n < P.X n := by
  have h : 1 ≤ P.d := P.d_pos
  nlinarith [P.X_pos n, P.pell n, mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (P.Y n))]

theorem X_add (m n : ℕ) : P.X (m+n) = P.X m * P.X n + P.d * (P.Y m * P.Y n) := by
  simp only [X,Y,pow_add,x_mul]

theorem Y_add (m n : ℕ) : P.Y (m+n) = P.X m * P.Y n + P.Y m * P.X n := by
  simp only [X,Y,pow_add,y_mul]

theorem X_double (n : ℕ) : P.X (2*n) = 2 * P.X n ^ 2 - 1 := by
  rw [two_mul, P.X_add]
  linear_combination -(P.pell n)

theorem Y_double (n : ℕ) : P.Y (2*n) = 2 * P.X n * P.Y n := by
  rw [two_mul, P.Y_add]
  ring

theorem real_pell (n : ℕ) : (P.X n : ℝ) ^ 2 - P.s ^ 2 * (P.Y n : ℝ) ^ 2 = 1 := by
  rw [P.s_sq]
  exact_mod_cast P.pell n

theorem power (n : ℕ) : P.E ^ n = P.X n + P.s * P.Y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, P.X_add, P.Y_add, P.X_one, P.Y_one, E]
    push_cast
    linear_combination (P.Y n : ℝ) * P.u.y * P.s_sq

theorem inverse (n : ℕ) : (P.E ^ n)⁻¹ = P.X n - P.s * P.Y n := by
  apply inv_eq_of_mul_eq_one_right
  rw [P.power]
  linear_combination P.real_pell n

theorem X_le_power (n : ℕ) : (P.X n : ℝ) ≤ P.E ^ n := by
  rw [P.power]
  exact le_add_of_nonneg_right (mul_nonneg P.s_pos.le (by exact_mod_cast P.Y_nonneg n))

theorem power_le_X (n : ℕ) : P.E ^ n ≤ 2 * (P.X n : ℝ) := by
  have hi : 0 < (P.E ^ n)⁻¹ := inv_pos.mpr (pow_pos P.E_pos _)
  rw [P.inverse] at hi
  rw [P.power]
  linarith

theorem product (n : ℕ) :
    4 * P.s * P.X n * P.Y n = P.E ^ (2*n) - (P.E ^ (2*n))⁻¹ := by
  rw [P.inverse, P.power, P.Y_double]
  push_cast
  ring

end Orbit
end BeyondBox.PellGaps
