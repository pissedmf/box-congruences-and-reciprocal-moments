module

public import BeyondBox.Tail.Mean

/-!
# Intermediate groups from the divisor average
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

structure Regular (C X δ K : ℝ) (r : ℚ) : Prop extends Range C X δ r where
  kp : 0 < K
  mean : ∀ D, 1 ≤ D → D ≤ exp (δ/4*log X) →
    ∑ w ∈ products r C X D, (w.divisors.card:ℝ) ≤ K * volume C X D * log (volume C X D)

theorem setup (m : Mean) (hc : 1 ≤ C) (h : 0 < δ) (hl : δ ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → Regular C X δ K r := by
  obtain ⟨K,Z,hk,hu⟩ := m (δ/4) (by positivity) (by linarith)
  refine ⟨K,hk,?_⟩
  have hh := tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop
    (show 0 < δ/4 by positivity))
  filter_upwards [eventually_ge_atTop (4*C^3),hh.eventually (eventually_ge_atTop
    (4+3*C^2+4*C)),tendsto_log_atTop.eventually (eventually_ge_atTop (2*Z))] with X hx he hz
  intro r hr
  have g : Range C X δ r := ⟨hc,hx,h,hl,hr⟩
  refine ⟨g,hk,?_⟩
  intro D hd ht
  refine hu _ ?_ _ (g.support hd ht) (g.level hd ht he)
  have hp : 0 < volume C X D := by
    have := g.cp
    have := g.xp
    have := zero_lt_one.trans_le hd
    unfold volume; positivity
  linarith [g.half hd ht,log_le_sub_one_of_pos hp]

variable {K : ℝ} (g : Regular C X δ K r)
include g

theorem Regular.middle (hd : 1 ≤ D) (ht : D ≤ exp (δ/4*log X))
    (he : log X ≤ exp (4/5*log D)) (h : A*B ≤ top C X D)
    (hs : ∀ v ∈ s, In (r:ℝ) A B (gap C X D) v) :
    D*s.card ≤ 8*K*C^3 * X * exp (-(δ/16)*log D) := by
  have hx := g.xp
  have hc := g.cp
  have hp := zero_lt_one.trans_le hd
  have hk := g.kp
  have hv : 0 < volume C X D := by unfold volume; positivity
  have hl := g.arc hd
  have hb := ((collect h hl.1 hl.2 hs).trans (g.mean D hd ht)).trans
    (mul_le_mul_of_nonneg_left (g.high hd) (by positivity))
  have hh : log X / D ≤ exp (-(δ/16)*log D) := by
    refine (div_le_div_of_nonneg_right he hp.le).trans ?_
    conv => lhs; rhs; rw [← exp_log hp]
    rw [← exp_sub,exp_le_exp]
    nlinarith [log_nonneg hd,g.toRange.small]
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*K*C^3*X))
  exact le_of_eq (by unfold volume; field_simp; ring)

end Tail

end BeyondBox.Pairs
