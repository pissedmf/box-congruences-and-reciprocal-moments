module

public import BeyondBox.SignedTest.Base
public import BeyondBox.MultiplierMoment.Subpower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform divisor costs and dyadic depth
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Filter Real SparseSieve

def DivisorBudget (X H : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X → (n.divisors.card:ℝ) ≤ H

theorem DivisorBudget.mono {U X H : ℝ} (h : DivisorBudget X H) (hu : U ≤ X) : DivisorBudget U H :=
  fun n hn hx => h n hn (hx.trans hu)

theorem log_vs_power {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ≤ c*x^e := by
  filter_upwards [(isLittleO_log_rpow_atTop he).bound hc,
    eventually_gt_atTop (1:ℝ)] with x hx h
  have h' : 0 < x := by linarith
  simpa only [Real.norm_eq_abs,abs_of_pos (log_pos h),
    abs_of_pos (rpow_pos_of_pos h' e)] using hx

theorem power_large {x : ℝ} (hx : 0 < x) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A ≤ (N:ℝ)^x :=
  ((tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)

theorem divisor_budget {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ N : ℕ in atTop, DivisorBudget ((N:ℝ)^3) ((N:ℝ)^β) := by
  filter_upwards [MultiplierMoment.eventually_cost 3 1 1 hβ] with N h
  obtain ⟨T,hT,hb⟩ := h
  intro n _ hn
  exact (hT.tau n (by exact_mod_cast hn)).trans (by simpa using hb)

theorem dyadic_depth {β : ℝ} (hβ : 0 < β) : ∀ᶠ N : ℕ in atTop,
    log N ≤ (N:ℝ)^β ∧ (N:ℝ)^2 ≤ 2^⌊(N:ℝ)^β⌋₊ := by
  have ht : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (log_vs_power hβ (show 0 < log 2/4 by positivity)),
    power_large hβ 2,eventually_gt_atTop (0:ℕ)] with N hlog hh hN
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast hN
  have hf := Nat.lt_floor_add_one ((N:ℝ)^β)
  have hm := mul_le_mul_of_nonneg_right
    (show (N:ℝ)^β/2 ≤ ⌊(N:ℝ)^β⌋₊ by linarith) hl.le
  refine ⟨hlog.trans (mul_le_of_le_one_left (by positivity) ?_),?_⟩
  · linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith

end BeyondBox.SignedTest
