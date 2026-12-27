module

public import BeyondBox.DivisorTransfer.Divisors

/-!
# The sum over all dyadic blocks with explicit logarithmic loss
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

variable {f : ZMod q → ℝ}

omit [NeZero q] in
theorem global (hv : Variation f D) (hw : Uniform f D Z)
    (hd : 0 ≤ D) (hz : 1 ≤ Z) (hq : 1 ≤ q) (hN : q ≤ N) :
    |∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)*f n| ≤
      16*D*(1+log N)^2*(Z*√((N:ℝ)/q)) := by
  let m := Nat.log 2 N
  have hM : N < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hm : (2:ℝ)^m ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hM' : ((m+1:ℕ):ℝ) ≤ 2*(1+log N) := by simpa using depth_bound hm
  rw [← as_divisor_sum f (by omega : N ≤ 2^(m+1)-1), dyadic]
  have ht := log_nonneg (Nat.one_le_cast.mpr (hq.trans hN) : 1 ≤ (N:ℝ))
  have hZ : 0 ≤ Z := zero_le_one.trans hz
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    block_bound hv hw hd hz hq hN i).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hM' (by positivity)).trans_eq ?_
  ring

end BeyondBox.DivisorTransfer
