module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Dyadic windows for the first factors of the modulus
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.CrossBoxes


/-- Number of consecutive dyadic starts allowed on each free axis. -/
def width (R : ℝ) := ⌊log R / (200 * log 2)⌋₊

/-- There are k free axes among k+1 factors. -/
def start (k : ℕ) (R : ℝ) := ⌊log R / ((k:ℝ)+1) / log 2⌋₊

def axis (k : ℕ) (R : ℝ) (j : Fin (width R)) := (2:ℝ)^(start k R + j.val)

variable {k : ℕ} {R : ℝ}

theorem ltwo : 0 < log 2 := log_pos (by norm_num)

theorem log_pos_of_large (hR : 400 * log 2 ≤ log R) : 0 < log R :=
  lt_of_lt_of_le (mul_pos (by norm_num) ltwo) hR

theorem width_lower (hR : 400 * log 2 ≤ log R) :
    1 / (400 * log 2) * log R ≤ (width R:ℝ) := by
  have ht := ltwo
  have hw : log R / (200 * log 2) < width R + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (by positivity)] at hw
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  linarith

theorem axis_pos (k : ℕ) (R : ℝ) (j : Fin (width R)) : 0 < axis k R j := by
  unfold axis
  positivity

theorem axis_gap (k : ℕ) {i j : Fin (width R)} (h : i < j) :
    2 * axis k R i ≤ axis k R j := by
  rw [axis,axis,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem axis_disjoint (k : ℕ) {i j : Fin (width R)} {z : ℝ}
    (hi : axis k R i ≤ z ∧ z < 2 * axis k R i)
    (hj : axis k R j ≤ z ∧ z < 2 * axis k R j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hi.2.not_ge ((axis_gap k h).trans hj.1))
  · exact h
  exact False.elim (hj.2.not_ge ((axis_gap k h).trans hi.1))

theorem axis_tolerance (k : ℕ) (hR : 400 * log 2 ≤ log R) (j : Fin (width R)) :
    |log (axis k R j) - log R / ((k:ℝ)+1)| ≤ log R/200 := by
  have ht := ltwo
  have hl := log_pos_of_large hR
  have ha : (start k R:ℝ) ≤ log R / ((k:ℝ)+1) / log 2 := Nat.floor_le (by positivity)
  have hb : log R / ((k:ℝ)+1) / log 2 < start k R + 1 := Nat.lt_floor_add_one _
  have hj : (j.val:ℝ) < log R / (200 * log 2) :=
    lt_of_lt_of_le (Nat.cast_lt.mpr j.isLt) (Nat.floor_le (by positivity))
  rw [le_div_iff₀ ht] at ha
  rw [div_lt_iff₀ ht] at hb
  rw [lt_div_iff₀ (by positivity)] at hj
  rw [axis,log_pow,Nat.cast_add,abs_le]
  have hj' := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) ht.le
  constructor <;> linarith

end BeyondBox.CrossBoxes
