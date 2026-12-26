module

public import BeyondBox.Sieve.RepeatCost
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# The exact first moment of the prime divisibility indicators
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

variable {X p r : ℕ} {S : Finset ℕ}

def segmentN (X : ℕ) := Icc 1 X

theorem segment_card (X : ℕ) : (segmentN X).card = X := by simp [segmentN]

theorem multiple_count (X d : ℕ) : (multiples (segmentN X) d).card = X/d := by
  have he : multiples (segmentN X) d =
      (range X.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [multiples,segmentN,mem_filter,mem_Icc,mem_range]
    omega
  rw [he,Nat.card_multiples']

theorem sum_hit (X p : ℕ) : ∑ n ∈ segmentN X, hit n p = ((X/p:ℕ):ℝ) := by
  rw [← multiple_count X p]
  simp only [hit,sum_boole,multiples]

theorem discrepancy {d : ℕ} (hd : 0 < d) (X : ℕ) :
    |((multiples (segmentN X) d).card:ℝ) - (X:ℝ)/d| ≤ 1 := by
  rw [multiple_count,abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le),neg_sub,sub_le_iff_le_add]
  rw [div_le_iff₀ (by exact_mod_cast hd),add_mul,one_mul,add_comm]
  exact_mod_cast (Nat.lt_div_mul_add hd (a := X)).le

theorem segment_distributed (X : ℕ) : Distribution (segmentN X) X 1 :=
  fun _ h => discrepancy h X

theorem mt_lower (X : ℕ) (hp : p.Prime) :
    (X:ℝ) * (p:ℝ)⁻¹ - 1 ≤ ∑ n ∈ segmentN X, hit n p := by
  rw [sum_hit,← div_eq_mul_inv]
  have h := discrepancy hp.pos X
  rw [multiple_count] at h
  linarith [(abs_le.mp h).1]

theorem distinct_sum (hp : ∀ p ∈ S, Nat.Prime p) {n : ℕ} (hn : n ≠ 0) :
    distinct S n = ∑ p ∈ S, hit n p := by
  have he : S ∩ n.primeFactors = S.filter fun p => p ∣ n := by
    ext p
    simp only [mem_inter,Nat.mem_primeFactors,mem_filter]
    grind
  rw [distinct,he]
  simp only [hit,sum_boole]

theorem first_lower (hp : ∀ p ∈ S, Nat.Prime p) (X : ℕ) :
    X * mass S - S.card ≤ ∑ n ∈ segmentN X, distinct S n := by
  have hh (n) (hn : n ∈ segmentN X) :=
    distinct_sum hp (show n ≠ 0 from (show 0 < n from (mem_Icc.mp hn).1).ne')
  rw [sum_congr rfl hh,sum_comm]
  have he := sum_le_sum (s := S) fun p h => mt_lower X (hp p h)
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at he
  exact he

end Size

end BeyondBox.Pairs
