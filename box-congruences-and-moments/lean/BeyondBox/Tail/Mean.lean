module

public import BeyondBox.Tail.Large

/-!
# The divisor average of Chan, Koymans, Pagano and Sofos

We isolate the specialization of arXiv:2402.08710, Theorem 1.9, with
indicator weights, f = τ, h(d) = 1/d and polynomial support.
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

def Mean : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 →
    ∃ K Z : ℝ, 0 < K ∧ ∀ M : ℝ, Z ≤ M → ∀ W : Finset ℕ,
      (∀ w ∈ W, 0 < w ∧ (w:ℝ) ≤ M^6) →
      Distribution W M (exp ((1-η)*log M)) →
      ∑ w ∈ W, (w.divisors.card:ℝ) ≤ K * M * log M

variable (g : Range C X δ r)
include g

theorem Range.low (hd : 1 ≤ D) (ht : D ≤ exp (δ/4*log X)) :
    (1-δ/2)*log X ≤ log (volume C X D) := by
  have hx := g.xp
  have hc := g.cp
  have hp := zero_lt_one.trans_le hd
  have hu : 1 ≤ 4*C^3 := by linarith [one_le_pow₀ (n := 3) g.big]
  have hi := log_le_log hp ht
  rw [log_exp] at hi
  rw [volume,log_div (by positivity) (by positivity),log_mul (by positivity) hx.ne',
    log_pow,Nat.cast_ofNat]
  linarith [log_nonneg hu]

theorem Range.half (hd : 1 ≤ D) (ht : D ≤ exp (δ/4*log X)) :
    log X/2 ≤ log (volume C X D) := by
  refine le_trans ?_ (g.low hd ht)
  nlinarith [log_nonneg g.base,g.small]

theorem Range.high (hd : 1 ≤ D) : log (volume C X D) ≤ 2*log X := by
  have hx := g.xp
  have hc := g.cp
  have hp := zero_lt_one.trans_le hd
  rw [volume,log_div (by positivity) (by positivity),log_mul (by positivity) hx.ne',
    log_pow,Nat.cast_ofNat]
  linarith [log_nonneg hd,log_le_log (by positivity) g.size]

theorem Range.support (hd : 1 ≤ D) (ht : D ≤ exp (δ/4*log X)) :
    ∀ w ∈ products r C X D, 0 < w ∧ (w:ℝ) ≤ (volume C X D)^6 := by
  have hx := g.xp
  have hc := g.cp
  have hp := zero_lt_one.trans_le hd
  intro w hw
  have hu := g.small_product hd hw
  refine ⟨hu.1,hu.2.trans ?_⟩
  have hv : 0 < volume C X D := by unfold volume; positivity
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
  push_cast
  linarith [g.half hd ht]

theorem Range.level (hd : 1 ≤ D) (ht : D ≤ exp (δ/4*log X))
    (he : 4+3*C^2+4*C ≤ exp (δ/4*log X)) :
    Distribution (products r C X D) (volume C X D) (exp ((1-δ/4)*log (volume C X D))) := by
  have hx := g.xp
  have hc := g.cp
  have hv := g.small
  have hm : 1 ≤ exp ((1-δ)*log X) :=
    one_le_exp (mul_nonneg (by linarith) (log_nonneg g.base))
  intro d hp
  refine (g.periods hd d hp).trans ?_
  calc
    _ ≤ (4+3*C^2+4*C)*exp ((1-δ)*log X) := by
      rw [add_assoc (4:ℝ),add_mul (4:ℝ)]
      exact add_le_add (le_mul_of_one_le_right (by norm_num) hm)
        (div_le_self (by positivity) hd)
    _ ≤ exp (δ/4*log X)*exp ((1-δ)*log X) :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.low hd ht) (by linarith : 0 ≤ 1-δ/4))
      nlinarith [mul_nonneg (sq_nonneg δ) (log_nonneg g.base)]

end Tail

end BeyondBox.Pairs
