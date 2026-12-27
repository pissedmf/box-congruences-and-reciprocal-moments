module

public import BeyondBox.ModularMoment.Side

/-!
# The open sixth moment supplies all required square estimates
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Real

variable {τ η δ C R N : ℝ} {q d H : ℕ}

theorem Stage.saving (s : Stage τ R N) (hC : 0 < C)
    (ht : 400*τ ≤ η) (hc : (2:ℝ)^8 * 20^2 * 2^6 * C ≤ R)
    (w : Window R N q) (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8)
    (b : Side R N H) :
    (2:ℝ)^8 * 20^2 * 2^6 * (C * ((q/d:ℕ):ℝ)^(-η)) * ((q/d:ℕ):ℝ)^4 <
      (1/R^20)^8 * (H:ℝ)^6 := by
  have hr := s.R_pos
  have hp := quotient_pos w.pos hd
  have hh := b.pos
  have hi := log_le_log (by positivity) hc
  have hj := (Stage.modulus w hd hs).2
  have hk := s.reduced_log w hd hs
  have ht' : 400*log R ≤ η * log ((q/d:ℕ):ℝ) := by
    rw [s.relation,← mul_assoc]
    exact mul_le_mul ht hk (log_nonneg s.site) (by linarith [s.pos])
  rw [← mul_assoc _ C, ← log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),log_pow]
  conv_rhs =>
    rw [log_mul (by positivity) (by positivity),log_pow,log_div (by norm_num) (by positivity),
      log_one,log_pow,log_pow]
  push_cast
  linear_combination hi + 4 * hj + ht' + 6 * b.lo + 101 * s.logR

/-- A single slowly growing power works simultaneously for every
eligible odd denominator, all its small-content reductions and all
translated squares. -/
theorem available (h : SixthInput) :
    ∃ τ : ℝ, 0 < τ ∧ 200*τ ≤ 1 ∧ ∀ᶠ N : ℝ in atTop,
      ∀ q : ℕ, Odd q → Window (N^τ) N q → ∃ H, Supply (N^τ) N q H := by
  obtain ⟨η,δ,C,hη,hδ,hC,h⟩ := h
  obtain ⟨τ,ht,hu,h₁,h₂⟩ := choose_rate hη hδ
  obtain ⟨q₀,hq₀⟩ := eventually_atTop.mp h
  have hg := tendsto_rpow_atTop ht
  refine ⟨τ,ht,hu,?_⟩
  filter_upwards [stage_eventually ht hu, eventually_ge_atTop (q₀:ℝ),
    hg.eventually (eventually_ge_atTop (Tail.cost (τ/6)^2)),
    hg.eventually (eventually_ge_atTop ((2:ℝ)^8 * 20^2 * 2^6 * C))]
    with N s hq hcost hconst
  intro q ho w
  obtain ⟨H,b⟩ := s.exists_side
  have he : 1 / (N^τ)^20 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ s.R_one)
  refine ⟨H,s.R_one,s.site,w.pos,(s.denominator w).1,(s.denominator w).2,b.pos,
    b.upper,(fun _ => s.divisors hcost),?_⟩
  intro d hd hs c hc u v
  have hp := quotient_pos w.pos hd
  have hR := s.R_pos
  have hN := s.N_pos
  have hi := s.reduced_scale w hd hs
  have hb : H ≤ q/d := Nat.cast_le (α:=ℝ) |>.mp
    ((b.upper.trans (mul_le_of_le_one_left hN.le he)).trans hi)
  have hw : Odd (q/d) := by
    rw [← Nat.mul_div_cancel' hd, Nat.odd_mul] at ho
    exact ho.2
  refine of_sixth hp b.pos hb (by positivity) he b.long
    (by positivity : 0 ≤ C * ((q/d:ℕ):ℝ)^(-η))
    (s.saving hC h₁ hconst w hd hs b) ?_ u v
  intro K hl hu
  exact hq₀ _ (Nat.cast_le.mp (hq.trans hi)) hw K
    (s.side_band h₂ w hd hs b hl hu) c hc

end BeyondBox.ModularMoment.Pair
