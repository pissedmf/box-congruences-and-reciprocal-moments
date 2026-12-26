module

public import BeyondBox.Thin.Scale

/-!
# Balancing area, short sides and the complement of the sieve
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

def budget (X H D ε : ℝ) := X/(H*D*exp (ε*log D))

structure Small (ε X J H D : ℝ) : Prop extends Scale ε X J where
  thinning : 1 ≤ H
  width : H ≤ Thin.width ε J
  level : 1 ≤ D
  endLevel : log D ≤ (1+2*ε)*J

variable (g : Small ε X J H D)
include g

theorem Small.hp : 0 < H := zero_lt_one.trans_le g.thinning

theorem Small.dp : 0 < D := zero_lt_one.trans_le g.level

theorem Small.bp : 0 < budget X H D ε := by
  have := g.hp
  have := g.dp
  have := g.xp
  unfold budget; positivity

theorem Small.area (hc : 0 < C) (h : A*B ≤ top C X D) :
    A*B*gap (C/H) X D ≤ C^3 * budget X H D ε := by
  have hx := g.xp
  have hp := g.hp
  have hd := g.dp
  have he : exp (ε*log D) ≤ D := (exp_le_exp.mpr
    (mul_le_of_le_one_left (log_nonneg g.level) (by linarith [g.small]))).trans_eq (exp_log hd)
  refine (mul_le_mul_of_nonneg_right h (by unfold gap; positivity : 0 ≤ gap (C/H) X D)).trans ?_
  unfold top gap budget
  field_simp
  exact he

theorem Small.floor : X / exp (8*J) ≤ budget X H D ε := by
  have hx := g.xp
  have hp := g.hp
  have hd := g.dp
  refine div_le_div_of_nonneg_left hx.le (by positivity) ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_mul (by positivity) (by positivity),
    log_mul hp.ne' hd.ne',log_exp,log_exp]
  have hh := log_le_log hp g.width
  rw [Thin.width,log_exp] at hh
  have h' : log D ≤ 2*J := by nlinarith [g.endLevel,g.small,g.jp]
  nlinarith [g.small,log_nonneg g.level,g.ep,g.jp]

theorem Small.boundary (hc : 0 < C) (h : A+B ≤ 2*C*X*exp J) :
    (A+B)/exp (start ε J) ≤ 2*C * budget X H D ε := by
  have hx := g.xp
  refine (div_le_div_of_nonneg_right h (exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g.floor (by positivity))
  field_simp
  rw [← exp_add,exp_le_exp]
  linarith [g.jp,g.lower]

theorem Small.missing (hc : 0 < C) (ha : 0 < A) (hb : 0 < B) (h : A*B ≤ top C X D) :
    min A B / stop ε J ≤ C * budget X H D ε := by
  have hx := g.xp
  have hp := g.hp
  have hd := g.dp
  have hm : min A B ≤ C*X/exp (log D/2) := by
    have hh := mul_le_mul (min_le_left A B) (min_le_right A B) (le_min ha.le hb.le) ha.le
    have he : (min A B)^2 ≤ (C*X/exp (log D/2))^2 := by
      rw [sq (min A B),div_pow,mul_pow,sq (exp _),← exp_add,add_halves,exp_log hd]
      exact hh.trans h
    exact le_of_sq_le_sq he (by positivity)
  refine (div_le_div_of_nonneg_right hm (exp_pos _).le).trans ?_
  unfold budget
  field_simp
  rw [← log_le_log_iff (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity),log_mul hp.ne' hd.ne',log_exp,
    log_mul (by positivity) (by positivity),log_exp,log_exp]
  have hh := log_le_log hp g.width
  rw [Thin.width,log_exp] at hh
  have ht : log D ≤ 2*J := by nlinarith [g.endLevel,g.small,g.jp]
  nlinarith [g.endLevel,g.ep,g.jp]

end Thin

end BeyondBox.Pairs
