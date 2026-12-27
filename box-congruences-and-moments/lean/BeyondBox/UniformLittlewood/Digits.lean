module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# C10. Choosing alternate children and decoding unit-interval digits
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

/-- Alternate ranks among a finite set of legal labels. -/
def alternate (s : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : 2*i < s.card then s.orderEmbOfFin rfl ⟨2*i,hi⟩ else 0

theorem alternate_mem {s : Finset ℕ} {i : ℕ} (hi : 2*i < s.card) : alternate s i ∈ s := by
  rw [alternate, dite_eq_left hi]
  exact orderEmbOfFin_mem _ _ _

private theorem order_gap {s : Finset ℕ} {i j : ℕ} (h : i ≤ j) (hj : j < s.card) :
    s.orderEmbOfFin rfl ⟨i,h.trans_lt hj⟩ + j ≤
      s.orderEmbOfFin rfl ⟨j,hj⟩ + i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have hj' : j < s.card := by omega
    have h₁ := ih hj'
    have h₂ : s.orderEmbOfFin rfl ⟨j,hj'⟩ < s.orderEmbOfFin rfl ⟨j+1,hj⟩ :=
      (s.orderEmbOfFin rfl).strictMono (show (⟨j,hj'⟩ : Fin s.card) < ⟨j+1,hj⟩ from
        Nat.lt_succ_self _)
    omega

theorem alternate_gap {s : Finset ℕ} {i j : ℕ} (h : i ≤ j) (hj : 2*j < s.card) :
    alternate s i + 2*j ≤ alternate s j + 2*i := by
  rw [alternate, dite_eq_left (by omega), alternate, dite_eq_left hj]
  exact order_gap (by omega) hj

abbrev Input := ↥(Set.Ico (0:ℝ) 1)

def digit (D : ℕ) (x : Input) : ℕ := ⌊D * (x:ℝ)⌋₊

theorem digit_lb (D : ℕ) (x : Input) : (digit D x : ℝ) ≤ D * (x:ℝ) :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) x.property.1)

theorem digit_ub (D : ℕ) (x : Input) : D * (x:ℝ) < digit D x + 1 :=
  Nat.lt_floor_add_one _

theorem digit_lt {D : ℕ} (hd : 0 < D) (x : Input) : digit D x < D := by
  have hh := mul_lt_mul_of_pos_left x.property.2 (show 0 < (D:ℝ) by positivity)
  rw [mul_one] at hh
  exact_mod_cast (digit_lb D x).trans_lt hh

def tailDigit (D : ℕ) (x : Input) : Input :=
  ⟨D * (x:ℝ) - digit D x, sub_nonneg.mpr (digit_lb D x), by linarith [digit_ub D x]⟩

theorem abs_mul_digit {D : ℕ} {x y : Input} (h : digit D x = digit D y) :
    D * |(x:ℝ)-y| = |(tailDigit D x:ℝ) - tailDigit D y| := by
  change _ = |D * (x:ℝ) - digit D x - (D * (y:ℝ) - digit D y)|
  rw [h,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D)]

theorem digits_apart {D : ℕ} {x y : Input} (h : digit D x < digit D y) :
    D * |(x:ℝ) - y| ≤ 2*((digit D y:ℝ)-digit D x) := by
  have h₀ : (digit D x:ℝ)+1 ≤ digit D y := by exact_mod_cast h
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D), ← abs_mul, mul_sub, abs_le]
  constructor <;> linarith [digit_lb D x,digit_lb D y,digit_ub D x,digit_ub D y]

end BeyondBox.UniformLittlewood
