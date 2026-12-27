module

public import BeyondBox.ModularMoment.Supply
public import BeyondBox.Tail.Divisor

/-!
# Power margins at the denominator and square scales
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Real

/-- The slowly growing factor satisfies log R = τ log N. -/
structure Stage (τ R N : ℝ) : Prop where
  pos : 0 < τ
  tiny : 200*τ ≤ 1
  lower : 20 ≤ R
  site : 1 ≤ N
  relation : log R = τ * log N

/-- The denominator lies between N to the three halves times R
and the same power times the cube of R. -/
structure Window (R N : ℝ) (q : ℕ) : Prop where
  pos : 0 < q
  lower : 3/2 * log N + log R ≤ log q
  upper : log q ≤ 3/2 * log N + 3*log R

/-- Existence of a fixed rate, chosen before the scale or the modulus. -/
theorem choose_rate {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ 200*τ ≤ 1 ∧ 400*τ ≤ η ∧ 50*τ ≤ δ := by
  let τ := min (1/200) (min (η/400) (δ/50))
  have ha : τ ≤ 1/200 := min_le_left _ _
  have hb : τ ≤ η/400 := (min_le_right _ _).trans (min_le_left _ _)
  have hc : τ ≤ δ/50 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨τ,by unfold τ; positivity,by linarith,by linarith,by linarith⟩

variable {τ R N : ℝ} {q d n : ℕ}

theorem stage_eventually (ht : 0 < τ) (hu : 200*τ ≤ 1) :
    ∀ᶠ N : ℝ in atTop, Stage τ (N^τ) N := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop ht).eventually (eventually_ge_atTop (20:ℝ))] with N hn hr
  exact ⟨ht,hu,hr,hn,log_rpow (zero_lt_one.trans_le hn) τ⟩

namespace Stage

variable (s : Stage τ R N)
include s

theorem R_one : 1 ≤ R := by linarith [s.lower]
theorem R_pos : 0 < R := zero_lt_one.trans_le s.R_one
theorem N_pos : 0 < N := zero_lt_one.trans_le s.site
theorem logR : 0 < log R := log_pos (by linarith [s.lower])
theorem gain : 200 * log R ≤ log N := by
  rw [s.relation, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right s.tiny (log_nonneg s.site)).trans_eq (one_mul _)

theorem R_le : R ≤ N := by
  rw [← log_le_log_iff s.R_pos s.N_pos]
  linarith [s.gain,s.logR]

theorem denominator (w : Window R N q) : R^8*N ≤ q ∧ (q:ℝ) ≤ N^2 := by
  have hn := s.N_pos
  have hr := s.R_pos
  have hp := w.pos
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) hn.ne',log_pow]
    push_cast
    linarith [s.gain,s.logR,w.lower]
  · rw [← log_le_log_iff (by positivity) (by positivity),log_pow]
    push_cast
    linarith [s.gain,s.logR,w.upper]

omit s in
theorem modulus (w : Window R N q) (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8) :
    3/2*log N - 7*log R ≤ log ((q/d:ℕ):ℝ) ∧
    log ((q/d:ℕ):ℝ) ≤ 3/2*log N + 3*log R := by
  have hp := w.pos
  have hd' := Nat.pos_of_dvd_of_pos hd hp
  have hu := log_le_log (Nat.cast_pos.mpr hd') hs
  have hl := log_nonneg (Nat.one_le_cast.mpr hd' : 1 ≤ (d:ℝ))
  rw [Nat.cast_div_charZero hd,log_div (by positivity) (by positivity)]
  rw [log_pow] at hu
  push_cast at hu
  constructor <;> linarith [w.lower,w.upper]

theorem divisors (hcost : Tail.cost (τ/6)^2 ≤ R) (hn : 0 < n)
    (ht : (n:ℝ) ≤ R^2*N^2) : (n.divisors.card:ℝ) ≤ R := by
  have hp : 0 < τ/6 := by linarith [s.pos]
  have hr := s.R_pos
  have hN := s.N_pos
  have he := Tail.pointwise hn hp (by linarith [s.tiny])
  have h₁ : Tail.cost (τ/6) ≤ √R := le_sqrt_of_sq_le hcost
  have h₂ : exp (τ/6*log n) ≤ √R := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_sqrt hr.le]
    have hb := log_le_log (Nat.cast_pos.mpr hn) ht
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hb
    push_cast at hb
    have hv : log n ≤ 3*log N := by linarith [s.gain,s.logR]
    rw [s.relation]
    linarith only [mul_le_mul_of_nonneg_left hv hp.le]
  exact he.trans ((mul_le_mul h₁ h₂ (exp_pos _).le (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt hr.le))

end Stage

end BeyondBox.ModularMoment.Pair
