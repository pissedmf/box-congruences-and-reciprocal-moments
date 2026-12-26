module

public import BeyondBox.Sieve.Repeated

/-!
# Even after counting divisors, the repeated-prime cost is small
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Sieve PrimeBins ArithmeticFunction
open scoped ContDiff

namespace Size

variable {q δ C : ℝ}

variable {w m u v : ℕ} {W : Finset ℕ}

theorem repeat_small (h : Mertens) (hq : 100000 ≤ q) :
    mass (medium q) * exp (-exp q) ≤ exp (-20073*q) := by
  have hh := (abs_le.mp (total h (show 20 ≤ q by linarith))).2
  have hx := pow_div_factorial_le_exp q (by linarith) 2
  norm_num at hx
  have ht : mass (medium q) ≤ exp (10000*q) := by linarith [add_one_le_exp (10000*q)]
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  nlinarith

theorem repeat_error (hc : 0 ≤ C) (hq : 1 ≤ q)
    (hh : 30000*q*Y q ≤ δ*L q) :
    exp (Y q) * (C * exp ((1-δ)*L q)) ≤ C * N q * exp (-20073*q) := by
  have hy : 1 ≤ Y q := one_le_exp (by linarith)
  rw [N,mul_left_comm,← exp_add,mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hc

def repeatedLow (q : ℝ) (W : Finset ℕ) :=
  (repeaters q W).filter fun w => (cardFactors w:ℝ) ≤ 20001*q

theorem discarded (h : Mertens) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∀ᶠ q : ℝ in atTop, ∀ ⦃W⦄, uniform W q δ C →
      ∑ w ∈ repeatedLow q W, (w.divisors.card:ℝ) ≤ 2*C*N q * exp (-72*q) := by
  filter_upwards [eventually_ge_atTop (100000:ℝ),large (C := 30000) hd] with q hq hh
  intro W hw
  have hz : 0 < N q := exp_pos _
  have ht := (repeaters_le hw hc).trans (add_le_add
    (mul_le_mul_of_nonneg_left (repeat_small h hq) (by positivity : 0 ≤ C * N q))
    (repeat_error hc (by linarith) hh))
  have hu (w) (hw' : w ∈ repeatedLow q W) :
      (w.divisors.card:ℝ) ≤ exp (20001*q) := Divisor.multiplicity (mem_filter.mp hw').2
  refine (sum_le_card_nsmul _ _ _ hu).trans ?_
  rw [nsmul_eq_mul]
  have hs : repeatedLow q W ⊆ repeaters q W := filter_subset _ _
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans ht)
    (exp_pos _).le).trans_eq ?_
  rw [show -72*q = -20073*q + 20001*q by ring,exp_add]
  ring

end Size

end BeyondBox.Pairs
