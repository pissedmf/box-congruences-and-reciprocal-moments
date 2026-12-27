module

public import BeyondBox.LocalAssembly.First
public import BeyondBox.LocalTitchmarsh.PowerSaving

/-!
# A single logarithmic allowance for marks, the reserve, prime powers and rounding
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples Real Filter

def allowance (η L : ℝ) := L ^ (-η/4)

def costExponent (k : ℕ) (D : ℝ) := 10 + (k:ℝ) * (D+2)

def rank (k : ℕ) (D : ℝ) := ⌈costExponent k D⌉₊

def partitions (δ : ℝ) := ⌈δ⌉₊ + 1

theorem absorb (c : ℝ) {x y : ℝ} (h : x < y) :
    ∀ᶠ L : ℝ in atTop, c * L^x ≤ L^y := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_ge_atTop c,
    eventually_gt_atTop (0:ℝ)] with L hc hl
  exact (mul_le_mul_of_nonneg_right hc (rpow_nonneg hl.le x)).trans_eq
    (by rw [← rpow_add hl, sub_add_cancel])

theorem power_saving (u : ℝ) :
    ∀ᶠ L : ℝ in atTop, exp (3*L/4) ≤ exp L * L ^ (-u) := by
  filter_upwards [log_small (show (0:ℝ) < 1 by norm_num) u (show (0:ℝ)<1/4 by norm_num),
    eventually_gt_atTop (0:ℝ)] with L h hl
  rw [rpow_one] at h
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
    log_mul (exp_pos _).ne' (by positivity), log_exp, log_rpow hl]
  linarith

theorem cell_count {δ L : ℝ} (hd : 0 ≤ δ) (hl : 3 ≤ L) :
    3 ≤ L ^ partitions δ ∧ 2 / L ^ (-δ) + 1 ≤ L ^ partitions δ := by
  have h₁ : 1 ≤ L := by linarith
  have h₀ : 0 < L := by linarith
  have hb := one_le_rpow h₁ hd
  have hc : L ^ δ ≤ L ^ ⌈δ⌉₊ := by
    exact (rpow_le_rpow_of_exponent_le h₁ (Nat.le_ceil δ)).trans_eq (rpow_natCast _ _)
  rw [partitions, pow_succ, rpow_neg h₀.le, div_inv_eq_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ L ^ ⌈δ⌉₊ by positivity)]

structure Small (k s : ℕ) (D δ η L : ℝ) : Prop where
  cells : 3 ≤ L ^ partitions δ
  mesh : 2 / L ^ (-δ) + 1 ≤ L ^ partitions δ
  fee : LocalAssembly.fee k ≤ L
  overlap : overlapConstant 3 * L ^ (-(1:ℝ)/2) ≤ allowance η L
  normalized : 8 * blockConstant k s * allowance η L ≤ 1
  tiny : exp (3*L/4) ≤ exp L * L ^ (-costExponent k D)
  marked : (15 * (5 * factor k)) * L ^ (-η) ≤ allowance η L
  first : charge k * (1 + blockConstant k s) * L ^ (-(η/3)) ≤ allowance η L
  both : L^(-η) + 2^k * L^(-(η/2)) ≤ allowance η L

theorem small_eventually (k s : ℕ) (D : ℝ) {δ η : ℝ}
    (hd : 0 ≤ δ) (hη : 0 < η) (hu : η < 1/16) :
    ∀ᶠ L : ℝ in atTop, Small k s D δ η L := by
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop (fee k),
    overlap_eventually 3 (show η < 2 by linarith),
    absorb (8 * blockConstant k s) (show -η/4 < 0 by linarith),
    power_saving (costExponent k D), absorb (15 * (5 * factor k)) (show -η < -η/4 by linarith),
    absorb (charge k * (1 + blockConstant k s)) (show -(η/3) < -η/4 by linarith),
    absorb (1 + 2^k) (show -(η/2) < -η/4 by linarith)]
    with L hL hf ho hn ht hm hs hdbl
  rw [rpow_zero] at hn
  refine ⟨(cell_count hd hL).1, (cell_count hd hL).2, hf, ho, hn, ht, hm, hs, ?_⟩
  refine le_trans ?_ hdbl
  rw [add_mul, one_mul]
  exact add_le_add (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) le_rfl

theorem overlap_power (k : ℕ) (s : ℤ) :
    ∃ depth : ℕ, ∀ᶠ L : ℝ in atTop, ∀ {X}, Envelope k s L X →
      multiplicityBudget (k+1) depth X * (2 * √(X:ℝ) * log X) ≤ exp (3*L/4) := by
  obtain ⟨d,hd⟩ := multiplicity_saving (k+1) (show (0:ℝ)<1/8 by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.1 hd
  refine ⟨d, ?_⟩
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (n:ℝ)] with L hL
  intro X e
  have hx : 0 < (X:ℝ) := Nat.cast_pos.mpr e.positive
  have hu : n ≤ X := by
    have he := mul_le_mul_of_nonneg_right (factor_large k) (exp_pos L).le
    exact Nat.cast_le.mp (show (n:ℝ) ≤ X by linarith [e.lower, exp_pos L])
  refine (hn X hu).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_rpow hx, log_exp]
  linarith [e.logUpper]

end BeyondBox.LocalAssembly
