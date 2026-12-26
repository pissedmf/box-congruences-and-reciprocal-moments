module

public import BeyondBox.Sieve.Primes

/-!
# A power-saving discrepancy pays for all the sifting terms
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

variable {W : Finset ℕ} {A : ℝ} {m : ℕ}

def uniform (W : Finset ℕ) (q δ C : ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ A ≤ C * N q ∧ Distribution W A (C * exp ((1-δ)*L q))

def normal (q : ℝ) (m : ℕ) :=
  Squarefree m ∧ m.primeFactors ⊆ medium q ∧ (m.primeFactors.card:ℝ) ≤ 30000*q

theorem normal.bound (h : normal q m) : log m ≤ 30000*q * Y q := by
  have hh : log m = ∑ p ∈ m.primeFactors, log p := by
    have he := congrArg (fun k : ℕ => log k) (Nat.prod_primeFactors_of_squarefree h.1)
    rw [Nat.cast_prod,log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)] at he
    exact he.symm
  rw [hh]
  refine (sum_le_card_nsmul m.primeFactors _ _ fun p hp => ceiling (h.2.1 hp)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.2.2 (exp_pos _).le

theorem errors (hc : 0 ≤ C)
    (hb : 30000*q*Y q + order q*Y q + 9998*q ≤ δ*L q) (hm : normal q m) :
    exp (order q * Y q) * (C * exp ((1-δ)*L q)) ≤ C * N q / m * exp (-9998*q) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm.1.ne_zero
  rw [mul_left_comm,← exp_add,N,div_mul_eq_mul_div,mul_assoc,← exp_add,mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [le_div_iff₀ hp,← exp_log hp,← exp_add,exp_le_exp]
  linarith [hm.bound]

def sieveConstant (C : ℝ) := C * (2*exp 2 + 1)

theorem sieve (h : Mertens) (hc : 0 ≤ C) (hq : 20 ≤ q)
    (hb : 30000*q*Y q + order q*Y q + 9998*q ≤ δ*L q) (hw : uniform W q δ C)
    (hm : normal q m) :
    ((avoid W (medium q) m).card:ℝ) ≤ sieveConstant C * N q / m * exp (-9998*q) := by
  obtain ⟨A,ha,ha',hd⟩ := hw
  have hS := total h hq
  have hs := upper_sieve hd ha (by positivity) (Nat.pos_of_ne_zero hm.1.ne_zero)
    (fun p hp => prime (q := q) hp) (even_order q)
    (deep (by linarith) (by linarith [(abs_le.mp hS).2])) (exp_pos (9999*q)).le
    (fun p hp => ceiling hp)
  have ht : A / m * (2 * exp (-mass (medium q))) ≤
      C * N q / m * (2 * exp (2 + -9998*q)) := by
    apply mul_le_mul (div_le_div_of_nonneg_right ha' (by positivity)) _ (by positivity)
      (div_nonneg (ha.trans ha') (by positivity))
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith [(abs_le.mp hS).1])) (by norm_num)
  refine hs.trans ((add_le_add ht (errors hc hb hm)).trans_eq ?_)
  unfold sieveConstant
  rw [exp_add]
  ring

end Size

end BeyondBox.Pairs
