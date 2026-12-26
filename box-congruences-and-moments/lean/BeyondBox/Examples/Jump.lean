module

public import BeyondBox.Examples.Digits

/-!
# A digit with prescribed two-sided jump size
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

variable {F : Rule}

def Jump (F : Rule) (n : ℕ) (H : ℝ) :=
  F n (prev F n) (sequence F n).den = ⌊Q (sequence F) n/H⌋₊

theorem prev_le (F : Rule) (n : ℕ) : (prev F n:ℝ) ≤ Q (sequence F) n := by
  cases n with
  | zero => exact (Nat.cast_zero (R:=ℝ)).le.trans (qpos _ _).le
  | succ n => rw [prev_next]; exact (chain F).monotone (Nat.le_succ n)

theorem step_formula (F : Rule) (n : ℕ) :
    Q (sequence F) (n+1) =
      (4+(F n (prev F n) (sequence F n).den:ℝ))*Q (sequence F) n+prev F n := by
  unfold Q
  exact_mod_cast recurrence F n

theorem Jump.lower (hj : Jump F n H) (hh : 0 < H) :
    Q (sequence F) n^2 ≤ H*Q (sequence F) (n+1) := by
  have hp := qpos (sequence F) n
  have hn := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (Q (sequence F) n/H))
  rw [step_formula,hj]
  linarith only [mul_lt_mul_of_pos_right hn hp,mul_pos hp hh,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (prev F n)) hh.le]

theorem Jump.upper (hj : Jump F n H) (hh : 0 < H) :
    H*Q (sequence F) (n+1) ≤ (5*H+Q (sequence F) n)*Q (sequence F) n := by
  have hp := qpos (sequence F) n
  have hn := (le_div_iff₀ hh).mp (Nat.floor_le (show 0 ≤ Q (sequence F) n/H by positivity))
  rw [step_formula,hj]
  linarith only [mul_le_mul_of_nonneg_right hn hp.le,
    mul_le_mul_of_nonneg_left (prev_le F n) hh.le]

end Examples

end Endpoint

end BeyondBox.Pairs
