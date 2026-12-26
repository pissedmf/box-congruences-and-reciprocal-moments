module

public import BeyondBox.Pairs.Coprime

/-!
# Dilation summands for the products that pass the count tests
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier

namespace Divisor

open PrimeBins ArithmeticFunction
open scoped ContDiff

variable {F : ℝ → ℂ} {q : ℝ} {w m : ℕ}

structure Good (q : ℝ) (w m : ℕ) : Prop where
  fits : PrimeBins.fits q m
  dvd : m ∣ w
  disjoint : m.Coprime (w / m)
  few : (cardFactors (w / m) : ℝ) ≤ 6*q

theorem multiplicity {n : ℕ} {a : ℝ} (h : (cardFactors n:ℝ) ≤ a) :
    (n.divisors.card:ℝ) ≤ exp a := by
  have hh := (Nat.cast_le (α := ℝ)).mpr (tau n)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh
  refine hh.trans ((pow_le_pow_left₀ (by norm_num) (show (2:ℝ) ≤ exp 1 by
    linarith [add_one_le_exp 1]) _).trans ?_)
  rw [← exp_natCast_mul,exp_le_exp,mul_one]
  exact h

variable (b : ℝ) (hc : HasCompactSupport F) (hd : Continuous F)
include hc hd

theorem Good.bound (h : Good q w m) (x : ℝ) :
    ‖value (translate F b) w x‖ ≤ exp (6*q) * score (translate F b) m := by
  have he := recombine h.disjoint (translate F b) x
  rw [Nat.mul_div_cancel' h.dvd] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul (w / m).divisors _ _ (fun e _ => le_score b hc hd m (x+log e))).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (multiplicity h.few) (score_nn b hc hd m)

theorem fiber {s : Finset ℕ} (h : ∀ w ∈ s, Good q w m)
    {G : ℕ → ℂ} {J : ℝ} (hg : ∀ w ∈ s, ‖G w‖ ≤ J) (hj : 0 ≤ J)
    {A : ℝ} (hs : (s.card:ℝ) ≤ A / m * exp (-9998*q)) (x : ℝ) :
    ∑ w ∈ s, ‖G w * value (translate F b) w x‖ ≤
      A * J * exp (-9992*q) * (score (translate F b) m / m) := by
  have hv := score_nn b hc hd m
  have hb (w) (hw : w ∈ s) : ‖G w * value (translate F b) w x‖ ≤
      J * (exp (6*q) * score (translate F b) m) := by
    rw [norm_mul]
    exact mul_le_mul (hg w hw) (Good.bound b hc hd (h _ hw) x) (norm_nonneg _) hj
  refine (sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hs (by positivity :
    0 ≤ J * (exp (6*q) * score (translate F b) m))).trans_eq ?_
  rw [show -9992*q = -9998*q + 6*q by ring,exp_add]
  ring

end Divisor

end BeyondBox.Pairs
