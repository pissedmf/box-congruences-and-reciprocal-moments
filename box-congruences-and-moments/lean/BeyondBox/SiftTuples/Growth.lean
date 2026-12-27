module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import BeyondBox.SiftTuples.Signs
public import Mathlib.Tactic.FieldSimp

/-!
# Uniform choices of sieve order and available growth
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Real Filter

/-- The cutoff in the order of the positive sieve for a prescribed logarithmic saving. -/
def sieveOrder (L A : ℝ) := ⌈(A + 8) * log L / log 2⌉₊

def logCut (x : ℝ) := ⌈exp x⌉₊

theorem logCut_pos (x : ℝ) : 0 < logCut x := Nat.ceil_pos.mpr (exp_pos _)

theorem logCut_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ≤ log (logCut x) ∧ log (logCut x) ≤ x + 1 := by
  have hp : 0 < (logCut x : ℝ) := by exact_mod_cast logCut_pos x
  constructor
  · exact (le_log_iff_exp_le hp).mpr (Nat.le_ceil _)
  · rw [log_le_iff_le_exp hp, exp_add]
    have h : (logCut x : ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith [one_le_exp hx, mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos x).le]

theorem log_small {η : ℝ} (hη : 0 < η) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ L : ℝ in atTop, x * log L ≤ y * L ^ η := by
  have h := (isLittleO_log_rpow_atTop hη).const_mul_left x
  filter_upwards [eventually_ge_atTop 0, h.bound hy] with L hL he
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL η)] at he
  exact (le_abs_self _).trans he

/-- All scalar requirements depend on the fixed exponents only.
The number of prime divisibility tests does not occur in this predicate. -/
structure Growth (L F A η : ℝ) : Prop where
  large : exp 1 ≤ L
  root : 8 ≤ L ^ (η/2)
  order : (sieveOrder L A : ℝ) ≤ L ^ η / 12
  length : (A + 4 + F) * log L ≤ L ^ η / 8
  rankin : (A + 12) * log L ≤ (log (3/2) / 3) * L ^ η

theorem growth_eventually (F : ℝ) {A η : ℝ} (ha : 0 ≤ A) (hη : 0 < η) :
    ∀ᶠ L in atTop, Growth L F A η := by
  have hc : 0 < log (3/2) / 3 := div_pos (log_pos (by norm_num)) (by norm_num)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (exp 1),
    (tendsto_rpow_atTop (show 0 < η/2 by positivity)).eventually (eventually_ge_atTop 8),
    log_small hη ((A + 8) / log 2 + 1) (by norm_num : (0:ℝ)<1/12),
    log_small hη (A + 4 + F) (by norm_num : (0:ℝ)<1/8),
    log_small hη (A + 12) hc] with L hL h₁ h₃ h₄ h₅
  refine ⟨hL,h₁,?_,by linarith,h₅⟩
  have hlog : 1 ≤ log L := (le_log_iff_exp_le ((exp_pos _).trans_le hL)).mpr hL
  have h₀ : 0 ≤ log L := by linarith
  unfold sieveOrder
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (A + 8) * log L / log 2)
  rw [mul_div_right_comm] at h ⊢
  linarith

theorem Growth.root_sq {L F A η : ℝ} (h : Growth L F A η) :
    64 ≤ L ^ η := by
  have hx : 0 < L := (exp_pos _).trans_le h.large
  have ht := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 8) h.root
  rw [← Real.rpow_add hx, add_halves] at ht
  norm_num at ht
  exact ht

end BeyondBox.SiftTuples

/-!
# Uniform quotient estimates extracted from one summatory input
-/

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

open Filter Real

/-- Theorem 2.1 of Humphries at exponent zero, weakened to inverse powers of log.
The constant is absorbed by increasing the log exponent. -/
def HumphriesInput : Prop :=
  ∀ B : ℝ, 0 < B → ∀ᶠ n : ℕ in atTop,
    |∑ k ∈ Ioc 0 n, Lio k| ≤ (log n)^(-B) * n

theorem liouville_uniform (h : HumphriesInput)
    {G η : ℝ} (hg : 0 < G) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ t : ℕ, L^(η/2) ≤ log t → LiouvilleInput t (L^(-G)) := by
  let B := 2*G/η
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h B hb)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show 0 < η/2 by positivity)).eventually
      (eventually_ge_atTop (N:ℝ))] with L hL h₀
  intro t ht n hn
  have hx : 0 < L^(η/2) := by positivity
  have ht₀ : 0 < t := Nat.pos_of_ne_zero (fun hzero => by
    have := hx.trans_le ht
    simp [hzero] at this)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht₀
  have hNt : N ≤ t := by
    have hlt := h₀.trans ht
    exact_mod_cast (show (N:ℝ) ≤ t by linarith [log_le_sub_one_of_pos ht'])
  refine (hN n (hNt.trans hn)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hn' := ht.trans (log_le_log ht' (by exact_mod_cast hn : (t:ℝ) ≤ n))
  refine (Real.rpow_le_rpow_of_nonpos hx hn' (neg_nonpos.mpr hb.le)).trans_eq ?_
  rw [← Real.rpow_mul hL.le, show η / 2 * -B = -G by unfold B; field_simp]

theorem Growth.quotient_log {L F A η m : ℝ} (h : Growth L F A η)
    (hm : L^η ≤ m) :
    L^(η/2) ≤ log (logCut (m/8)) := by
  have hx : 0 < L := (exp_pos _).trans_le h.large
  have hh := mul_le_mul_of_nonneg_left h.root (Real.rpow_nonneg hx.le (η/2))
  rw [← Real.rpow_add hx, add_halves] at hh
  refine le_trans ?_ (logCut_bounds (show 0 ≤ m/8 by linarith [h.root_sq])).1
  linarith

end BeyondBox.SiftTuples
