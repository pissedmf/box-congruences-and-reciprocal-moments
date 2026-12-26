module

public import BeyondBox.Thin.Small

/-!
# The original divisor mean at a shifted scale

Writing the thinning parameter as b³, change (X,D) to (X b,D b²).
The horizontal product limit stays fixed and the gap divides by b³.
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

structure Shift (δ ε X J b : ℝ) : Prop extends Scale ε X J where
  coeff : Loss δ ε
  low : 1 ≤ b
  high : b^3 ≤ width ε J
  room' : 10^4*J ≤ δ^2 * log X

variable (g : Shift δ ε X J b)
include g

theorem Shift.bp : 0 < b := zero_lt_one.trans_le g.low

theorem Shift.lb : log b ≤ J := by
  have hh := log_le_log (pow_pos g.bp 3) g.high
  rw [log_pow,width,log_exp] at hh
  push_cast at hh
  nlinarith [g.ep,g.jp]

theorem Shift.pad : 10^4*J ≤ δ*log X := by
  refine g.room'.trans (mul_le_mul_of_nonneg_right ?_ (log_pos g.base).le)
  nlinarith [g.coeff.pos,g.coeff.small]

theorem Shift.expand : log (X*b) ≤ 2*log X := by
  rw [log_mul g.xp.ne' g.bp.ne']
  linarith [g.lb,g.pad,g.jp,
    mul_le_mul_of_nonneg_right g.coeff.small (log_pos g.base).le]

theorem Shift.window (w : Window X δ r) : Window (X*b) (δ/2) r := by
  have hx := g.xp
  have hb := g.bp
  have hδ := g.coeff.pos
  have hh : b*exp (δ/2*log (X*b)) ≤ exp (δ*log X) := by
    rw [← log_le_log_iff (by positivity) (exp_pos _),
      log_mul hb.ne' (exp_pos _).ne',log_exp,log_exp,log_mul hx.ne' hb.ne']
    nlinarith [g.lb,g.pad,g.jp,g.coeff.small]
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh hx.le).trans w.left
  have hv := (le_mul_of_one_le_left (exp_pos _).le g.low).trans hh
  exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg r.den)).trans
    (w.right.trans (by gcongr; exact le_mul_of_one_le_right hx.le g.low))

omit g in
theorem shifts (h : Loss δ ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H, 1 ≤ H → H ≤ width ε (time X) →
      ∃ b, H = b^3 ∧ Shift δ ε X (time X) b := by
  have hp := h.pos
  filter_upwards [scales h.ep h.tiny,late.eventually (absorb (c:=10^4) zero_lt_one
    (show 0 < δ^2 by positivity))] with X g h'
  intro H hH hu
  have ht := zero_lt_one.trans_le hH
  let b := exp (log H/3)
  have he : H = b^3 := by
    unfold b
    rw [← exp_natCast_mul,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num),
      exp_log ht]
  refine ⟨b,he,g,h,one_le_exp (div_nonneg (log_nonneg hH) (by norm_num)),he ▸ hu,?_⟩
  simpa only [one_mul,g.time] using h'

theorem Shift.top (C D : ℝ) : top C (X*b) (D*b^2) = top C X D := by
  have := g.bp
  unfold Tail.top
  rw [mul_pow,← mul_assoc,mul_div_mul_right _ _ (by positivity)]

omit g in
theorem shifted_gap (X b C D : ℝ) : gap C (X*b) (D*b^2) = gap (C/b^3) X D := by
  rw [gap,gap,← div_mul_eq_div_div,show X*b*(D*b^2) = b^3*(X*D) by ring]

end Thin

end BeyondBox.Pairs
