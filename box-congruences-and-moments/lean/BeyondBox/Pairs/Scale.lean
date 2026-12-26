module

public import BeyondBox.Pairs.OneBand

/-!
# The logarithmic bands and their nested resonance thresholds
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

structure Scale where
  q : ℝ
  P : ℝ
  large : 2 < exp q
  period : exp (10000*q) ≤ P

namespace Scale

variable (S : Scale) (m : Block)

theorem pos : 0 < S.q := exp_lt_exp.mp (by rw [exp_zero]; linarith [S.large])

theorem period_pos : 0 < S.P := (exp_pos _).trans_le S.period

def top (m : ℕ) := S.P * exp (S.q*(1-m))

def threshold (j : BoxIndex) := 2 * S.P * exp (-S.q * (level j - 1))

theorem top_anti : Antitone S.top := by
  intro i j h
  have he : (i:ℝ) ≤ j := by exact_mod_cast h
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) S.pos.le)) S.period_pos.le

theorem last : S.top 10001 = S.P * exp (-10000*S.q) := by
  unfold top
  congr 2
  push_cast
  ring

theorem top_large {i : ℕ} (hi : i ≤ 10001) : 1 ≤ S.top i := by
  refine le_trans ?_ (S.top_anti hi)
  rw [last,neg_mul,exp_neg,← div_eq_mul_inv]
  exact (one_le_div (exp_pos _)).mpr S.period

theorem threshold_anti : Antitone S.threshold := by
  intro i j h
  have he : level i ≤ level j := add_le_add_left (Nat.cast_le.mpr h) _
  have hp := S.period_pos
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr S.pos.le)))
    (by positivity)

theorem small (i : Fin (depth m.val)) :
    S.threshold (select m.val i) < S.top (m.val+1) := by
  have hp := S.period_pos
  rw [threshold,select_level,top,Nat.cast_add,Nat.cast_one]
  calc
    _ < exp S.q * S.P * exp (-S.q * ((m.val:ℝ)+2+i.val-1)) := by gcongr; exact S.large
    _ = S.P * exp (-S.q*((m.val:ℝ)+i.val)) := by
      rw [mul_comm _ S.P,mul_assoc,← exp_add]
      congr 2
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      rw [exp_le_exp]
      nlinarith [mul_nonneg S.pos.le (Nat.cast_nonneg (α := ℝ) i.val)]

theorem step (i : ℕ) :
    S.top m.val * exp (-S.q*((i:ℝ)+1)) = S.top (m.val+1+i) := by
  rw [top,top,mul_assoc,← exp_add]
  push_cast
  congr 2
  ring

def band : Band (depth m.val) where
  H := S.top m.val
  q := S.q
  b i := S.threshold (select m.val i)
  large := S.top_large (by omega)
  pos := S.pos.le
  down := by
    intro i j h
    exact S.threshold_anti (show select m.val i ≤ select m.val j from
      Nat.add_le_add_left h _)
  low i := by have := S.period_pos; unfold threshold; positivity
  room i := by
    rw [S.step m]
    have hi := i.isLt
    unfold depth at hi
    exact S.top_large (by omega)
  small i := by
    rw [S.step m,threshold,select_level,top,mul_assoc]
    push_cast
    have hp := S.period_pos
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hp.le)
      (by norm_num)
    linarith [S.pos]

end Scale

end BeyondBox.Pairs
