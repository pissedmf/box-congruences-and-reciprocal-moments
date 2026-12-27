module

public import BeyondBox.CrossCensus.Progressions
public import BeyondBox.CrossCensus.Squares

/-!
# Combined error and density budget for the regular sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossCensus

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {K : ℝ} {L P p : ℕ} {s : Scale} {z : Triple} {x : Row}

private lemma budget {T a : ℝ} {I : Finset ℕ} {V : ℕ → Finset Row}
    {R F : ℕ → ℝ} (s : Scale) (hT : 0 ≤ T) (ha : 0 ≤ a)
    (hr : ∑ i ∈ I, R i ≤ 1/100) (hf : ∑ i ∈ I, F i ≤ s.t^5)
    (h : ∀ i ∈ I, ((V i).card:ℝ) ≤ a * (T * R i + F i * (s.W/s.t^14))) :
    ((I.biUnion V).card:ℝ) ≤ a * (T * (1/100) + s.W/s.t^9) := by
  have hw := width s
  have ht := one_pos.trans_le s.start
  refine (rows_cost I V _ h).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_mul]
  have hpow : s.t^5 * (s.W / s.t^14) = s.W / s.t^9 := by
    rw [show 14 = 5+9 by decide,pow_add]
    field_simp
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hr hT) ?_) ha
  exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans_eq hpow

private lemma card_cost {I : Finset ℕ} {Y : ℝ} (h : (I.card:ℝ) ≤ Y) :
    ∑ _ ∈ I, (1:ℝ) ≤ Y := by simpa using h

private lemma card_pair (U V : Finset Row) :
    ((U ∪ V).card:ℝ) ≤ (U.card:ℝ) + V.card := by exact_mod_cast card_union_le U V

namespace Early

variable (e : Early A B K P s z)
include e

theorem removal (hPL : P = primorial L) (hd : 4*A^3 + 27*B^2 ≠ 0)
    (hL : (4*A^3 + 27*B^2).natAbs ≤ L) (hl : 100 ≤ L) :
    ((rejected A B K s L P z).card:ℝ) ≤ main K s P z * (1/20) + 5 * (s.W/s.t^9) := by
  have ht := one_pos.trans_le s.start
  have hm : 0 ≤ main K s P z := main_nonneg e.hk
  have hf := factors_card e.ht (mul_pos (jpos e.hz) (qpos e.hz)) (jq_size e.ht e.hz)
  have hj := budget (V := divides K s P z) s hm (by norm_num : (0:ℝ) ≤ 1)
    e.hz.inv.le (card_cost hf) (fun p hp => by simpa using e.divides_le hp)
  have hs := budget (V := squares A B K s P z) s hm (by norm_num : (0:ℝ) ≤ 3)
    (primes_tail hl (s.t^5)) (card_cost (primes_card (by positivity)))
    (fun p hp => by simpa using e.squares_le hPL hd hL hp)
  have hc := budget (V := common K s P z) s hm (by norm_num : (0:ℝ) ≤ 1)
    (primes_tail hl (s.t^270)) (primes_reciprocal L e.ht)
    (fun p hp => by simpa using e.common_le hPL hp)
  unfold rejected
  refine (card_pair _ _).trans ((add_le_add ((card_pair _ _).trans
    (add_le_add hj hs)) hc).trans_eq ?_)
  ring

theorem size : s.W ≤ 64 * (P:ℝ)^2 * s.t^7 * main K s P z := by
  have hp : 0 < (P:ℝ) := by exact_mod_cast e.hp
  have hq : 0 < (z.q:ℝ) := by exact_mod_cast qpos e.hz
  have ht := one_pos.trans_le s.start
  have hw := width s
  have hq' : (z.q:ℝ)^2 ≤ 64 * s.t^1007 := by
    refine (pow_le_pow_left₀ hq.le e.hz.qlt.le 2).trans ?_
    rw [mul_pow]
    norm_num
    exact s.rle
  rw [main,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ s.W * ((P:ℝ)^2 * (64 * s.t^1007)) := by gcongr
    _ ≤ s.W * ((P:ℝ)^2 * (64 * s.t^1007)) * K :=
      le_mul_of_one_le_right (by positivity) e.hk
    _ = _ := by
      rw [Scale.H,show 1007 = 7 + 1000 by decide,pow_add]
      ring

end Early

end BeyondBox.CrossCensus
