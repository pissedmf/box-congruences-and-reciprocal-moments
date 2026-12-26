module

public import BeyondBox.Thin.Rescale

/-!
# Middle-sized groups after the cubic change of scale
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

variable (g : Shift δ ε X J b) (hd : 1 ≤ D) (a : Tail.Regular C (X*b) (δ/2) K r)
include g hd a

theorem Shift.middle (ht : D*b^2 ≤ exp (δ/2/4*log (X*b))) (hl : (1+2*ε)*J ≤ log D)
    (h : A*B ≤ Tail.top C X D) (hs : ∀ v ∈ s, In (r:ℝ) A B (gap (C/b^3) X D) v) :
    (s.card:ℝ) ≤ 16*K*C^3 * budget X (b^3) D ε := by
  have hx := g.xp
  have hb := g.bp
  have hp := zero_lt_one.trans_le hd
  have hc := a.cp
  have hk := a.kp
  have hd' := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (n:=2) g.low)
  rw [← g.top C D] at h
  rw [← shifted_gap] at hs
  obtain ⟨h₀,h₁⟩ := a.arc hd'
  have hm := (Tail.collect h h₀ h₁ hs).trans (a.mean _ hd' ht)
  have hh := (a.high hd').trans (mul_le_mul_of_nonneg_left g.expand (by norm_num))
  have hr : log X * exp (ε*log D) ≤ D := by
    rw [← g.time,← exp_add,← le_log_iff_exp_le hp]
    have he : 1/2 ≤ 1-ε := by linarith [g.small]
    have he' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-ε by linarith)
    have ha : J ≤ (1-ε)*((1+2*ε)*J) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left g.jp.le (by nlinarith [g.ep,g.small])
    linarith
  refine hm.trans ((mul_le_mul_of_nonneg_left hh
    (by unfold Tail.volume; positivity)).trans ?_)
  unfold Tail.volume budget
  field_simp
  linarith only [hr]

omit a in
theorem Shift.late (ht : exp (δ/2/4*log (X*b)) ≤ D*b^2) :
    b^2 * exp (ε*log D) * exp (-(δ/2/16)*log (D*b^2)) ≤ 1 := by
  have hx := g.xp
  have hb := g.bp
  have hp := zero_lt_one.trans_le hd
  rw [← log_le_log_iff (by positivity) (by norm_num : (0:ℝ)<1), log_one,
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp,log_exp,
    log_mul hp.ne' (by positivity),log_pow,Nat.cast_ofNat]
  have hh := log_le_log (exp_pos _) ht
  rw [log_exp,log_mul hx.ne' hb.ne',log_mul hp.ne' (by positivity),log_pow,Nat.cast_ofNat] at hh
  have hδ := g.coeff.pos
  have he : δ * log b ≤ J := by nlinarith [g.lb,log_nonneg g.low,g.coeff.small]
  linarith only [g.room',mul_le_mul_of_nonneg_left hh hδ.le,g.lb,he,g.jp,
    mul_nonneg (sq_nonneg δ) (log_nonneg g.low),mul_nonneg hδ.le (log_nonneg g.low),
    mul_le_mul_of_nonneg_right g.coeff.limit (log_nonneg hd)]

end Thin

end BeyondBox.Pairs
