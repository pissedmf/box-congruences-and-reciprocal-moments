module

public import BeyondBox.TwistParameters.Local
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Recovering exact local square parts from divisibility masses
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

/-- The uniform projective root bound costs a bounded factor per prime.
The external constant can absorb exceptional charts and contents. -/
theorem mass_decay {σ : ℕ → ℝ} {C B : ℝ} (hC : 0 < C) (hb : 1 ≤ B)
    (h : ∀ q : ℕ, 0 < q → σ q ≤ C * B ^ q.primeFactors.card / (q : ℝ)^2)
    {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, 0 < q → σ q ≤ K * (q : ℝ) ^ (-2+ε) := by
  obtain ⟨J, hj, hg⟩ := BoxMoments.omega_subpower hb he
  have hj' := zero_lt_one.trans_le hj
  refine ⟨C*J, mul_pos hC hj', fun q hq => (h q hq).trans ?_⟩
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  have hu := mul_le_mul_of_nonneg_left (hg q hq) hC.le
  refine (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans_eq ?_
  rw [show (-2+ε : ℝ) = ε - (2 : ℕ) by push_cast; ring,
    Real.rpow_sub_natCast hp.ne']
  ring

namespace Strata

variable (D : Strata)

/-- Haar mass of vectors with square part divisible by h, obtained by summing
the exact strata. -/
def rho (h : ℕ) : ℝ :=
  ∑' t, if h ∣ t then D.mass t else 0

private def entry (s t k : ℕ) : ℝ :=
  if s*k ∣ t then mob k * D.mass t else 0

private lemma entry_off (s t k : ℕ) (hk : k ∉ t.divisors) : D.entry s t k = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [entry, D.zero]
  · unfold entry
    exact ite_eq_right fun hd => hk (Nat.mem_divisors.mpr
      ⟨dvd_trans (dvd_mul_left _ _) hd, ht⟩)

private lemma entry_sum (s t : ℕ) :
    ∑' k, D.entry s t k = if t = s then D.mass t else 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [entry, D.zero]
  by_cases hd : s ∣ t
  · have hp := Nat.pos_of_ne_zero ht
    have hs := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,ht⟩)
    have ht' := Nat.div_pos (Nat.le_of_dvd hp hd) hs
    have h : t.divisors.filter (fun k => s*k ∣ t) = (t/s).divisors := by
      ext k
      rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd hd]
      exact ⟨fun e => ⟨e.2, ht'.ne'⟩, fun e =>
        ⟨⟨dvd_trans (dvd_mul_left _ _) e.1, ht⟩, e.1⟩⟩
    rw [tsum_eq_sum (D.entry_off s t)]
    unfold entry
    rw [← sum_filter, h, ← sum_mul, mob_sum]
    by_cases e : t = s
    · subst s
      simp [Nat.div_self hp]
    · simp [e, show t/s ≠ 1 from fun hh => e (Nat.eq_of_dvd_of_div_eq_one hd hh).symm]
  · have h (k : ℕ) : ¬s*k ∣ t := fun he => hd (dvd_trans (dvd_mul_right _ _) he)
    have h' : t ≠ s := fun e => hd (dvd_of_eq e.symm)
    simp [entry, h, h']

private lemma entry_norm (s t : ℕ) :
    (∑' k, ‖D.entry s t k‖) ≤ D.cost t / D.sector := by
  rw [tsum_eq_sum (f := fun k => ‖D.entry s t k‖) (s := t.divisors) (fun k hk => by rw [D.entry_off _ _ _ hk, norm_zero])]
  refine (sum_le_card_nsmul _ _ (D.mass t) (fun k _ => ?_)).trans ?_
  · rw [Real.norm_eq_abs, entry]
    split
    · rw [abs_mul, abs_of_nonneg (D.nonneg _)]
      exact mul_le_of_le_one_left (D.nonneg _) (mob_abs _)
    · rw [abs_zero]
      exact D.nonneg _
  rw [nsmul_eq_mul, le_div_iff₀ D.sector_pos]
  rcases eq_or_ne t 0 with rfl | ht
  · simp [cost, envelope, D.zero]
  have hn : (t.divisors.card : ℝ) ≤ (t.divisors.card : ℝ)^2+1 := by
    nlinarith [sq_nonneg ((t.divisors.card : ℝ) - 1)]
  have hu : D.sector * D.mass t ≤ D.envelope t :=
    (D.lower t).trans ((le_abs_self _).trans (D.upper _))
  have hb := D.envelope_nonneg t
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  rw [mul_assoc, mul_comm (D.mass t)]
  exact (mul_le_mul hn hu (mul_nonneg D.sector_pos.le (D.nonneg _))
    (by positivity)).trans (le_mul_of_one_le_right (by positivity)
      (one_le_rpow ht' (by norm_num)))

private lemma entry_summable (s : ℕ) : Summable (Function.uncurry (D.entry s)) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  constructor
  · intro t
    exact summable_of_ne_finset_zero (s := t.divisors)
      fun k hk => by simp [Function.uncurry, D.entry_off _ _ _ hk]
  · exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      (D.entry_norm s) (D.cost_summable.div_const _)

/-- Inclusion and exclusion is justified by absolute convergence, even at bad
primes. The mass need not factor over primes. -/
theorem inversion (s : ℕ) :
    D.mass s = ∑' k, mob k * D.rho (s*k) := by
  have h := (D.entry_summable s).tsum_comm
  simp_rw [D.entry_sum] at h
  rw [tsum_ite_eq] at h
  refine h.symm.trans (tsum_congr fun k => ?_)
  rw [rho, ← tsum_mul_left]
  apply tsum_congr
  intro t
  simp [entry, mul_ite]

/-- The coefficient in the slack range is the real volume times a weighted
moment of the exact local square-part distribution. -/
theorem slack_constant {n : ℕ} {V : ℝ}
    (h : ∀ t : ℕ, D.integral t = V * ((t : ℝ) ^ (4 / (n:ℝ)) * D.mass t)) :
    D.constant = V * ∑' s : ℕ, (s : ℝ) ^ (4 / (n:ℝ)) *
      (∑' k, mob k * D.rho (s*k)) := by
  rw [constant, ← tsum_mul_left]
  apply tsum_congr
  intro t
  rw [← D.inversion, h]

end Strata

end BeyondBox.TwistParameters
