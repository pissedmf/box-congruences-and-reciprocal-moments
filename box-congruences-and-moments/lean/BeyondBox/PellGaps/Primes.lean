module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# Products of odd primes and their logarithmic size
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real Filter
open scoped Topology

def primeSet (x : ℕ) : Finset ℕ := x.primesLE.erase 2
def primeProduct (x : ℕ) : ℕ := ∏ p ∈ primeSet x, p
def primeCount (x : ℕ) := (primeSet x).card
def stage (b x : ℕ) : ℕ := (2*x+1)*b*primeProduct x

theorem primeSet_mem {p x : ℕ} (hp : p ∈ primeSet x) :
    p.Prime ∧ Odd p ∧ p ≤ x := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hm
  exact ⟨hpr,hpr.odd_of_ne_two hne,hle⟩

theorem primeProduct_odd (x : ℕ) : Odd (primeProduct x) := by
  rw [← Nat.coprime_two_left]
  exact Nat.Coprime.prod_right fun _ hp ↦ Nat.coprime_two_left.mpr (primeSet_mem hp).2.1

theorem stage_odd {b : ℕ} (hb : Odd b) (x : ℕ) : Odd (stage b x) :=
  ((show Odd (2*x+1) from ⟨x,rfl⟩).mul hb).mul (primeProduct_odd x)

theorem divisors_of_primes {D : Finset ℕ} (hp : ∀ p ∈ D, p.Prime) :
    (∏ p ∈ D, p).divisors.card = 2 ^ D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hpd ih =>
    have hpr := hp _ (mem_insert_self p D)
    have hD (q) (hq : q ∈ D) := hp q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ D, q) :=
      Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hpr (hD q hq)).mpr
        (fun he ↦ hpd (he ▸ hq))
    rw [prod_insert hpd, hc.card_divisors_mul, ih hD, card_insert_of_notMem hpd, pow_succ',
      hpr.divisors]
    simp [hpr.ne_one.symm]

theorem primeProduct_card (x : ℕ) : (primeProduct x).divisors.card = 2 ^ primeCount x :=
  divisors_of_primes fun _ hp ↦ (primeSet_mem hp).1

theorem primeCount_le (x : ℕ) : primeCount x ≤ x := by
  have hs : primeSet x ⊆ Icc 1 x := fun p hp ↦ mem_Icc.mpr
    ⟨(primeSet_mem hp).1.pos,(primeSet_mem hp).2.2⟩
  simpa [primeCount,Nat.card_Icc] using card_le_card hs

theorem primeCount_tendsto : Tendsto primeCount atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (b+1)),
    eventually_ge_atTop 2] with x hx h₂
  have h : 2 ∈ x.primesLE := Nat.mem_primesLE.mpr ⟨h₂,Nat.prime_two⟩
  rw [primeCount, primeSet, card_erase_of_mem h, Nat.primesLE_card_eq_primeCounting]
  omega

theorem log_primeProduct (x : ℕ) :
    log (primeProduct x) = ∑ p ∈ primeSet x, log (p : ℝ) := by
  rw [primeProduct, Nat.cast_prod, log_prod]
  exact fun _ hp ↦ (Nat.cast_pos.mpr (primeSet_mem hp).1.pos).ne'

theorem log_primeProduct_le (x : ℕ) :
    log (primeProduct x) ≤ primeCount x * log x := by
  rw [log_primeProduct]
  have h (p) (hp : p ∈ primeSet x) : log p ≤ log x :=
    log_le_log (Nat.cast_pos.mpr (primeSet_mem hp).1.pos) (by exact_mod_cast (primeSet_mem hp).2.2)
  simpa [primeCount] using sum_le_sum h

theorem log_primeProduct_asymptotic :
    Tendsto (fun x : ℕ ↦ log (primeProduct x) / x) atTop (𝓝 1) := by
  have ht := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Tendsto (fun x : ℕ ↦ log 2 / (x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  rw [← sub_zero (1 : ℝ)]
  refine (ht.sub hc).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have h : 2 ∈ x.primesLE := Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩
  simp only [Function.comp_apply, Chebyshev.theta_eq_sum_primesLE_log, log_primeProduct, primeSet]
  rw [← add_sum_erase _ _ h, Nat.cast_ofNat]
  ring

theorem log_nat_div_nat : Tendsto (fun x : ℕ ↦ log x / (x : ℝ)) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem log_stage_asymptotic {b : ℕ} (hb : 0 < b) :
    Tendsto (fun x : ℕ ↦ log (stage b x) / x) atTop (𝓝 1) := by
  have hb' := Nat.cast_pos (α := ℝ) |>.mpr hb
  have ht : Tendsto (fun x : ℕ ↦ log (↑(2*x+1 : ℕ) : ℝ) / x) atTop (𝓝 0) := by
    have ht' := (tendsto_const_div_atTop_nhds_zero_nat (log 3)).add log_nat_div_nat
    rw [add_zero] at ht'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' ?_ ?_
    · filter_upwards with x
      exact div_nonneg (log_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) x]))
        (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
      rw [← add_div, ← log_mul (by norm_num) (by positivity)]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg x)
      exact log_le_log (by positivity) (by push_cast; linarith)
  have hv := (ht.add (tendsto_const_div_atTop_nhds_zero_nat (log b))).add
    log_primeProduct_asymptotic
  rw [add_zero, zero_add] at hv
  refine hv.congr (fun x ↦ ?_)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (primeProduct_odd x).pos
  rw [stage, Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) hp.ne',
    log_mul (by positivity) hb'.ne', add_div, add_div]

def number (x : ℕ) : ℕ := 2^(2^primeCount x - 1)

theorem shifted_stage {b : ℕ} (hb : 0 < b) (C : ℝ) :
    Tendsto (fun x : ℕ ↦ (log (stage b x) + C) / x) atTop (𝓝 1) := by
  simpa only [add_div,add_zero] using (log_stage_asymptotic hb).add
    (tendsto_const_div_atTop_nhds_zero_nat C)

end BeyondBox.PellGaps
