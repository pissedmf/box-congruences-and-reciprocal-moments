module

public import BeyondBox.CommonFrequency.Phase
public import BeyondBox.Tail.Divisor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A subpower loss uniform over every auxiliary modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real BeyondBox.Pairs.Tail

theorem gap {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^a < (n : ℝ)^b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop C),eventually_gt_atTop 0] with n hn hn'
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn'
  have hc : C < (n : ℝ)^(b-a) := hn
  rwa [rpow_sub hpos,lt_div_iff₀ (by positivity)] at hc

theorem fee_power {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    fee n ≤ (1 + 4/δ) * (1 + (n : ℝ)) ^ δ := by
  have h : (0 : ℝ) < 1+n := by positivity
  have ht := log_le_sub_one_of_pos (rpow_pos_of_pos h δ)
  rw [log_rpow h] at ht
  have hl := one_le_rpow (show (1:ℝ) ≤ 1+n by simp) hd.le
  rw [fee,height]
  field_simp
  nlinarith only [ht,mul_le_mul_of_nonneg_left hl hd.le]

theorem loss_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, Loss q ((q : ℝ)^ε) := by
  let δ := min (ε/6) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_right _ _
  have hgap : 3 * δ < ε := by linarith [show δ ≤ ε/6 from min_le_left _ _]
  filter_upwards [eventually_ge_atTop 12,gap hgap (cost δ),gap hgap (1+4/δ)] with q hq hc hl
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hp := zero_le_one.trans hq'
  have h (m : ℝ) (hm : 0 ≤ m) (hu : m ≤ q^3) : m ^ δ ≤ (q : ℝ)^(3*δ) := by
    rw [rpow_mul hp,show (q:ℝ)^(3:ℝ)=(q:ℝ)^3 by norm_num]
    exact rpow_le_rpow hm hu hd.le
  have hz (n : ℕ) (hn : n ≤ 10*q*q+1) : (1 : ℝ)+n ≤ q^3 := by
    have hnat : 1+n ≤ q^3 := by
      have ht := Nat.mul_le_mul_right (q*q) hq
      nlinarith
    exact_mod_cast hnat
  refine ⟨one_le_rpow hq' he.le,?_,?_⟩
  · intro n hn
    by_cases hn' : n = 0
    · rw [hn']
      simp
      positivity
    have hdv := pointwise (Nat.pos_of_ne_zero hn') hd hd'
    rw [mul_comm δ,← Real.rpow_def_of_pos (by positivity)] at hdv
    exact (hdv.trans (mul_le_mul_of_nonneg_left (h n (Nat.cast_nonneg _)
      ((le_add_of_nonneg_left zero_le_one).trans (hz _ hn))) (exp_pos _).le)).trans hc.le
  · intro n hn
    exact ((fee_power hd n).trans (mul_le_mul_of_nonneg_left (h _ (by positivity) (hz n hn))
      (by positivity))).trans hl.le

end BeyondBox.CommonFrequency
