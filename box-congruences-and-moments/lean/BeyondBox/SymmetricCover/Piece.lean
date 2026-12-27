module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# An elementary bound for the adjusted Euler factors
-/

@[expose] public section

noncomputable section

open Set
open scoped Classical

namespace BeyondBox.SymmetricCover

/-- The first n positive powers. -/
def trunc : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, z => trunc n z + z ^ (n + 1)

theorem trunc_eq (n : ℕ) (z : ℝ) : trunc n z * (1 - z) = z - z ^ (n + 1) := by
  induction n with
  | zero => simp [trunc]
  | succ n ih =>
    rw [trunc, add_mul, ih, pow_succ z (n + 1)]
    ring

/-- One signed factor, (1 - sign * x ^ j) ^ w. -/
structure Piece where
  j : ℕ
  w : ℤ
  neg : Bool

namespace Piece

def sign (t : Piece) : ℝ := if t.neg then -1 else 1
def cost (t : Piece) := t.w.natAbs * t.j
def argument (t : Piece) (x : ℝ) := t.sign * x ^ t.j
def logTerm (t : Piece) (x : ℝ) := (t.w : ℝ) * Real.log (1 - t.argument x)
def d (t : Piece) (x : ℝ) :=
  (t.w : ℝ) * (-(t.sign * ((t.j : ℝ) * x ^ (t.j - 1))) / (1 - t.argument x))
def initial (t : Piece) (x : ℝ) :=
  (t.w : ℝ) * t.j * trunc (49 / t.j) (t.argument x)

variable {t : Piece} {x : ℝ}

theorem arg_abs (t : Piece) (hx : 0 ≤ x) : |t.argument x| = x ^ t.j := by
  rw [argument, abs_mul, abs_of_nonneg (pow_nonneg hx t.j)]
  unfold sign
  split <;> simp

theorem denominator_bound (ht : 0 < t.j) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    1 / 2 ≤ 1 - t.argument x := by
  have h₁ : x ≤ 1 := hx.2.trans (by norm_num)
  have h := (le_abs_self (t.argument x)).trans_eq (arg_abs t hx.1)
  linarith [pow_le_of_le_one hx.1 h₁ ht.ne', hx.2]

theorem log_deriv (ht : 0 < t.j) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    HasDerivAt t.logTerm (t.d x) x := by
  have h : 1 - t.argument x ≠ 0 := by linarith [denominator_bound ht hx]
  have he := ((hasDerivAt_pow t.j x).const_mul t.sign).const_sub 1
  exact (he.log h).const_mul (t.w : ℝ)

theorem remainder_identity (ht : 0 < t.j) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    x * t.d x + t.initial x =
      -((t.w : ℝ) * t.j) * t.argument x ^ (49 / t.j + 1) / (1 - t.argument x) := by
  have h : 1 - t.argument x ≠ 0 := by linarith [denominator_bound ht hx]
  have he : x ^ (t.j - 1) * x = x ^ t.j := by
    rw [← pow_succ, Nat.sub_add_cancel ht]
  have h₁ : x * t.d x = -((t.w : ℝ) * t.j) * t.argument x / (1 - t.argument x) := by
    rw [d, ← mul_div_assoc, ← mul_div_assoc]
    congr 1
    rw [argument, ← he]
    ring
  rw [h₁, initial]
  apply mul_right_cancel₀ h
  rw [add_mul, div_mul_cancel₀ _ h, div_mul_cancel₀ _ h]
  linear_combination (t.w : ℝ) * t.j * trunc_eq (49 / t.j) (t.argument x)

theorem remainder (ht : 0 < t.j) (hx : x ∈ Icc (0 : ℝ) (1 / 5)) :
    |x * t.d x + t.initial x| ≤ 2 * t.cost * x ^ 50 := by
  have hd := denominator_bound ht hx
  have h₁ : x ≤ 1 := hx.2.trans (by norm_num)
  have hk : 50 ≤ t.j * (49 / t.j + 1) := by
    have h := Nat.mod_lt 49 ht
    have hq := Nat.mod_add_div 49 t.j
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [remainder_identity ht hx, abs_div, abs_mul, abs_neg, abs_mul, abs_pow, arg_abs _ hx.1,
    abs_of_pos (by linarith : 0 < 1 - t.argument x), ← pow_mul, cost,
    Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (show (0 : ℝ) ≤ t.j by positivity)]
  have hpow := pow_le_pow_of_le_one hx.1 h₁ hk
  apply (div_le_iff₀ (by linarith : 0 < 1 - t.argument x)).mpr
  calc
    _ ≤ |(t.w : ℝ)| * t.j * x ^ 50 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 * (|(t.w : ℝ)| * t.j) * x ^ 50 * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by have := hx.1; positivity)

end Piece

end BeyondBox.SymmetricCover
