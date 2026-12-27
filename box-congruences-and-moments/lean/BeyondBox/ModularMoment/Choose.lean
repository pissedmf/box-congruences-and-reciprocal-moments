module

public import BeyondBox.ModularMoment.Odd
public import BeyondBox.ModularMoment.Rates

/-!
# Selecting an odd denominator at every large real scale
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Arc Real

variable {τ R N α : ℝ}

theorem Stage.choose (s : Stage τ R N)
    (h : ∀ r : ℚ, |α*r.den-r.num| ≤ 1/exp (3/2*log N+2*log R) →
      exp (3/2*log N+2*log R) ≤ exp ((2+τ/4-1)*log r.den)) :
    ∃ r : ℚ, Odd r.den ∧ Window R N r.den ∧ |α-r| * N^3 ≤ 2/R^2 := by
  have hp : 1 ≤ exp (3/2*log N+2*log R) :=
    one_le_exp (by linarith [s.logR,s.gain])
  obtain ⟨r,hr,he⟩ := approximate α hp
  obtain ⟨r',ho,hl,hu,hb⟩ := odd_approximation hr he
  have hq : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have hq' : 0 < (r'.den:ℝ) := Nat.cast_pos.mpr r'.den_pos
  have h₁ := exp_le_exp.mp (h r he)
  have h₂ := (log_le_iff_le_exp hq).mpr hr
  have h₃ : log r.den ≤ 2 * log N := by linarith [s.logR,s.gain]
  have h₄ : τ * log r.den ≤ 2 * log R := by
    rw [s.relation]
    linarith only [mul_le_mul_of_nonneg_left h₃ s.pos.le]
  have h₅ : 3/2 * log N + log R ≤ log r.den := by linarith
  refine ⟨r',ho,⟨r'.den_pos,h₅.trans (log_le_log hq (Nat.cast_le.mpr hl)),?_⟩,?_⟩
  · have h₆ := log_le_log hq' (Nat.cast_le (α:=ℝ) |>.mpr hu)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) hq.ne'] at h₆
    linarith [log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith [s.lower] : (2:ℝ) ≤ R)]
  · have hn := s.N_pos
    have hr' := s.R_pos
    have ht : N^3*R^2 ≤ (r.den:ℝ)^2 := by
      rw [← log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
      push_cast
      linarith
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ N^3)).trans ?_
    field_simp
    linarith only [ht]

theorem near (ht : 0 < τ) (hu : 200*τ ≤ 1) (hi : Irrational α)
    (hc : ¬ LiouvilleWith (2+τ/4) α) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∃ r : ℚ, Odd r.den ∧ Window (N^τ) N r.den ∧ |α-r| * N^3 ≤ ε := by
  obtain ⟨D,hD⟩ := eventually_atTop.mp (Limit.lower hi hc)
  have hg := ((tendsto_pow_atTop (α:=ℝ) (by decide : 2 ≠ 0)).comp
    (tendsto_rpow_atTop ht)).const_div_atTop 2
  filter_upwards [stage_eventually ht hu,eventually_ge_atTop D,
    hg.eventually (gt_mem_nhds he)] with N s hN hh
  have h : D ≤ exp (3/2*log N+2*log (N^τ)) := by
    refine hN.trans ((log_le_iff_le_exp s.N_pos).mp ?_)
    linarith [s.logR,s.gain]
  obtain ⟨r,ho,hw,hr⟩ := s.choose (hD _ h)
  exact ⟨r,ho,hw,hr.trans (le_of_lt hh)⟩

end BeyondBox.ModularMoment.Pair
