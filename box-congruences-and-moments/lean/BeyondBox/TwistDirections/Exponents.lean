module

public import BeyondBox.TwistDirections.Dyadic

/-!
# Power margins for both ranges of the square-part sieve
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology

/-- The total square-divisor cutoff inside the logarithmic polytope. -/
def cutoffExp (α η : ℝ) := 4*α - η

def windowExp (α η : ℝ) := 1/4 + cutoffExp α η / 2

def heightExp (α : ℝ) := 1/4 + 2*α

def truncExp (long : Bool) (η : ℝ) : ℝ := if long then η/20 else 1/10

def lossExp (η : ℝ) := η/10000

def faceExp (η : ℝ) := 2*(η/20)-η

/-- M is a common subpower allowance. Twenty powers suffice even after all
the divisor estimates and summation over shells. -/
structure Margins (long : Bool) (α η X M : ℝ) : Prop where
  large : 2 ≤ X
  budget : 1 ≤ M
  log : 1 + Real.log X ≤ M
  dyadic : logs X ≤ M
  trunc : M^20 ≤ X^(truncExp long η)
  order : X^(truncExp long η) ≤ Real.sqrt X
  moduli : M^20 * X^(truncExp long η) * X^(cutoffExp α η) ≤ Real.sqrt X
  windows : M^20 * X^(windowExp α η) ≤ Real.sqrt X
  regular : long = false →
    M^20 * X^(truncExp long η) * X^(cutoffExp α η) * X^(windowExp α η) ≤ Real.sqrt X
  singular : long = true → M^20 * X^(truncExp long η) * X^(faceExp η) ≤ 1
  cubic : long = false → M^20 * X^(3*heightExp α/2) ≤ Real.sqrt X
  mixed : long = false →
    M^20 * (X^(heightExp α))^2 ≤ Real.sqrt X * Real.sqrt (X^(truncExp long η))

variable {α η X M : ℝ} {long : Bool}

private theorem logs_small {ε : ℝ} (hε : 0 < ε) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, 1 + Real.log X / C ≤ X^ε := by
  have ht := (isLittleO_log_rpow_atTop hε).bound (show 0 < C/2 by positivity)
  filter_upwards [eventually_gt_atTop (1:ℝ), ht, (tendsto_rpow_atTop hε).eventually
    (eventually_ge_atTop (2:ℝ))] with X hX h h2
  have hx : 0 < X := by linarith
  simp only [Real.norm_eq_abs, abs_of_pos (Real.log_pos hX), abs_of_pos
    (Real.rpow_pos_of_pos hx ε)] at h
  have hp : Real.log X / C ≤ X^ε / 2 := by
    rw [div_le_iff₀ hC]
    linarith
  linarith

theorem eventually_margins (_hα : 0 < α) (hα' : α ≤ 1/8)
    (ha : long = false → α ≤ 1/88) (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ X : ℝ in atTop, Margins long α η X (X^(lossExp η)) := by
  have he : 0 < lossExp η := by unfold lossExp; positivity
  filter_upwards [eventually_ge_atTop (2:ℝ), logs_small he 1 zero_lt_one,
    logs_small he (Real.log 2) (Real.log_pos (by norm_num))] with X hX h1 h2
  have hx : 0 < X := by linarith
  have hx' : 1 ≤ X := by linarith
  have hp : (X^(lossExp η))^20 = X^(20*lossExp η) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1
    push_cast
    ring
  refine ⟨hX, Real.one_le_rpow hx' he.le, by simpa using h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    cases long <;> simp [truncExp,lossExp] <;> linarith
  · rw [Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    cases long <;> simp [truncExp] <;> linarith
  · rw [hp, ← Real.rpow_add hx, ← Real.rpow_add hx, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    cases long <;> simp [truncExp,cutoffExp,lossExp] at * <;> linarith
  · rw [hp, ← Real.rpow_add hx, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    unfold lossExp windowExp cutoffExp
    linarith
  · intro h
    rw [hp, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    simp [truncExp,windowExp,cutoffExp,lossExp,h]
    linarith [ha h]
  · intro h
    rw [hp, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_zero X]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    simp [truncExp,lossExp,faceExp,h]
    linarith
  · intro h
    rw [hp, ← Real.rpow_add hx, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    unfold lossExp heightExp
    linarith [ha h]
  · intro h
    rw [hp, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    apply Real.rpow_le_rpow_of_exponent_le hx'
    simp [truncExp,lossExp,heightExp,h]
    linarith [ha h]

theorem Margins.coarse (D : Margins long α η X M) :
    2*M*Real.sqrt X*X ≤ (X^2)^2 := by
  have hX := D.large
  have hM := D.budget
  have hsq : M ≤ Real.sqrt X :=
    (le_self_pow₀ hM (by norm_num : 20 ≠ 0)).trans (D.trunc.trans D.order)
  have hx : 0 < X := by linarith
  have hm : M * Real.sqrt X ≤ X := by
    simpa only [← sq, Real.sq_sqrt hx.le] using
      mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg X)
  calc
    _ ≤ 2 * X * X := by nlinarith [mul_le_mul_of_nonneg_right hm hx.le]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ X^2 by nlinarith) (sq_nonneg X)]

end BeyondBox.TwistDirections
