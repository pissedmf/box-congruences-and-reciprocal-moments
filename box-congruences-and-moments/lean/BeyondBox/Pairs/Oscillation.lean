module

public import BeyondBox.Pairs.Scale

/-!
# Matching the prime sum range to the frequency calculation
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

namespace Scale

variable (S : Scale) (m : Block)

variable {R : Experiment BoxIndex}

structure Regular (R : Experiment BoxIndex) : Prop where
  many : ∀ j, 1.999*S.q ≤ R.count j
  decay : ∀ j z, exp S.q < |z| * exp (S.q * level j) → |z| ≤ 16 * exp S.q →
    |(R.bins j).oscillation (2*S.P*z)| ≤ allowance

theorem bounded (k : Freq) (hk : (S.band m).good k) (a : Finset Ix) :
    |test k (sign a)| ≤ 16 * (S.P * exp S.q) := by
  have hh : (S.band m).H ≤ S.P * exp S.q := by
    simpa [top,band] using S.top_anti (Nat.zero_le m.val)
  change |∑ i, sign a i * (k i:ℝ)| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (i) (_ : i ∈ univ) : |sign a i * (k i:ℝ)| ≤ S.P * exp S.q := by
    have h : |sign a i| = 1 := by simp [sign]; split <;> simp
    rw [abs_mul,h,one_mul]
    exact (hk.2.1 _).trans hh
  simpa only [sum_const,card_univ,sixteen,nsmul_eq_mul,Nat.cast_ofNat] using sum_le_sum he

theorem range {j : BoxIndex} {t : ℝ} (ht : S.threshold j < |t|)
    (hu : |t| ≤ 16 * (S.P * exp S.q)) :
    exp S.q < |t/(2*S.P)| * exp (S.q * level j) ∧ |t/(2*S.P)| ≤ 16 * exp S.q := by
  have hp := S.period_pos
  have hd : 0 < 2*S.P := by positivity
  rw [abs_div,abs_of_pos hd]
  constructor
  · rw [← div_lt_iff₀ (exp_pos _),lt_div_iff₀ hd,← exp_sub,mul_comm]
    rw [threshold,show -S.q*(level j - 1) = S.q-S.q * level j by ring] at ht
    exact ht
  · rw [div_le_iff₀ hd]
    nlinarith [mul_pos hp (exp_pos S.q)]

def effective (h : S.Regular R) : R.Effective (S.band m) where
  index := select m.val
  many i := h.many _
  cancel k hk i s ht := by
    have hh := S.range (j := select m.val i) ht (S.bounded m k hk s)
    have he := h.decay (select m.val i) _ hh.1 hh.2
    rw [mul_div_cancel₀ _ (show 2*S.P ≠ 0 by have := S.period_pos; positivity)] at he
    exact he

end Scale

end BeyondBox.Pairs
