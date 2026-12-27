module

public import BeyondBox.DivisorPoisson.PrimeBlocks
public import BeyondBox.DivisorPoisson.Pressure

/-!
# Scale separation uniform in the integer cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open Real Filter DivisorProfile

theorem eventually_exp_linear {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ n : ℕ in atTop, b*n + c ≤ exp (a*n) := by
  have ht : Tendsto (fun n : ℕ => a * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  filter_upwards [((tendsto_exp_div_pow_atTop 1).comp ht).eventually
    (eventually_ge_atTop ((b+|c|)/a)), eventually_ge_atTop 1] with n hn hn'
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hh : (b+|c|)/a ≤ exp (a*n) / (a*n)^1 := hn
  rw [pow_one, le_div_iff₀ (by positivity), ← mul_assoc,
    div_mul_cancel₀ _ ha.ne'] at hh
  exact le_trans (by nlinarith [le_abs_self c, abs_nonneg c]) hh

namespace Rates

variable {r k J : ℕ} {b C c X : ℝ} (p : Rates r b C)

def speed := p.A/b - p.B

theorem speed_pos : 0 < p.speed := sub_pos.mpr p.gap

theorem edge_minimum (hX : 1 < X) (h : (2:ℝ)^k ≤ (log X)^b) :
    exp (p.speed * p.depth k) ≤ p.edge X (p.depth k) := by
  have hb : 0 < b := by linarith [p.hb]
  have hl := log_pos hX
  have hu := (le_log_iff_exp_le (rpow_pos_of_pos hl b)).mpr ((p.radius_lower k).trans h)
  rw [log_rpow hl] at hu
  have he : p.A / b * p.depth k ≤ log (log X) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb, mul_comm (log _)]
    exact hu
  rw [speed, sub_mul, sub_eq_add_neg, exp_add, edge, neg_mul]
  exact mul_le_mul_of_nonneg_right ((le_log_iff_exp_le hl).mp he) (exp_pos _).le

def barrier := 2 * C * (1 + p.m * (r:ℝ)) / p.tolerance

theorem tolerance_pos : 0 < p.tolerance := exp_pos _

theorem barrier_le :
    C * (1 + p.m * (r:ℝ)) * exp (-p.barrier) ≤ p.tolerance / 2 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp p.barrier) p.tolerance_pos.le
  have he : p.tolerance * p.barrier = 2 * C * (1+p.m*(r:ℝ)) :=
    mul_div_cancel₀ _ p.tolerance_pos.ne'
  linarith [p.tolerance_pos]

structure Regime (c : ℝ) (J : ℕ) : Prop where
  prime : log 100 ≤ exp (p.speed * J)
  square : 2 * (J:ℝ) ≤ exp (p.speed * J)
  mass : (J:ℝ) * (p.B+C) ≤ exp J
  slow : 2 * C / p.tolerance ≤ exp (((p.A-p.B)/(p.m+24 : ℝ)) * J - p.B)
  fast : p.A * (J+1:ℝ) + p.barrier ≤ c * exp (p.speed/2 * J)

theorem eventual_regime (hc : 0 < c) : ∀ᶠ J : ℕ in atTop, p.Regime c J := by
  have ha : 0 < p.A - p.B := sub_pos.mpr (lt_trans
    (by nlinarith [p.hB,p.hb] : p.B < b * p.B) p.size)
  have hs : 0 < (p.A-p.B)/(p.m+24 : ℝ) := by positivity
  filter_upwards [eventually_exp_linear p.speed_pos 0 (log 100),
    eventually_exp_linear p.speed_pos 2 0,
    eventually_exp_linear (show (0:ℝ)<1 by norm_num) (p.B+C) 0,
    eventually_exp_linear hs 0 (2*C/p.tolerance * exp p.B),
    eventually_exp_linear (half_pos p.speed_pos) (p.A/c) ((p.A+p.barrier)/c)]
      with J hp hsq hm hs' hf
  refine ⟨by simpa using hp, by simpa using hsq, by simpa [mul_comm] using hm, ?_, ?_⟩
  · rw [exp_sub, le_div_iff₀ (exp_pos _)]
    simpa using hs'
  · rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ hc] at hf
    linarith

theorem Regime.squares {p : Rates r b C} (hg : p.Regime c J)
    (H : Harper C c) (hX : 1 < X) (h : exp (p.speed * J) ≤ p.edge X J) :
    squareCost (allPrimes (p.block X : Blocks J)) ≤ exp (-(J:ℝ)) := by
  refine (p.total_square H hX (hg.prime.trans h)).trans ?_
  refine (mul_le_mul_of_nonneg_right hg.mass (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith [hg.square.trans h]

theorem Regime.fast_bound {p : Rates r b C} (hg : p.Regime c J)
    (hc : 0 < c) {a t : ℝ} (ha : exp (p.speed * J) ≤ a)
    (ht : |t| ≤ p.m * (r:ℝ) * exp (p.A * (J+1 : ℝ))) :
    C * (1+|t|) * exp (-c * sqrt a) ≤ p.tolerance / 2 := by
  have hsq : exp (p.speed / 2 * J) ≤ sqrt a := by
    apply le_sqrt_of_sq_le
    rw [sq, ← exp_add, show p.speed/2*J+p.speed/2*J=p.speed*J by ring]
    exact ha
  have hv : p.A*(J+1 : ℝ) + p.barrier ≤ c * sqrt a :=
    hg.fast.trans (mul_le_mul_of_nonneg_left hsq hc.le)
  have hw : 1 + |t| ≤ (1+p.m*(r:ℝ)) * exp (p.A*(J+1 : ℝ)) := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_exp_iff.mpr (mul_nonneg p.Apos.le (by positivity))) ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw p.hC)
    (exp_pos _).le).trans ?_
  rw [← mul_assoc, mul_assoc, ← exp_add]
  refine le_trans ?_ p.barrier_le
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith))
    (mul_nonneg p.hC (by positivity))

end Rates

end BeyondBox.DivisorPoisson
