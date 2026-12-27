module

public import BeyondBox.RadicalBound.Base
public import BoxMoments.Support.Primes

/-!
# A good prime for a simultaneous logarithmic cutoff
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real

/-- The sum on any subset of the prime divisors is bounded by the
logarithm of the radical. -/
theorem log_sum_le {m : ℕ} {P : Finset ℕ} (hP : P ⊆ m.primeFactors) :
    ∑ p ∈ P, log (p : ℝ) ≤ log (UniqueFactorizationMonoid.radical m : ℕ) := by
  rw [log_radical]
  exact sum_le_sum_of_subset_of_nonneg hP fun p hp _ =>
    log_nonneg (by exact_mod_cast Nat.pos_of_mem_primeFactors hp)

variable {A : Type*} {height : A → ℝ} {F : A → ℕ} {n : ℕ}

/-- Specialize the fixed-prime lemma of Box Moments to varying height
and score parameters. The number of excluded primes per nonzero value
has a fixed bound, and the chosen prime keeps half the arguments. -/
theorem Growth.half (g : Growth height F n) {ε : ℝ} (he : 0 < ε)
    {K : ℝ} (hk : g.cost < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ h b : ℝ, 0 ≤ h → 0 ≤ b → ∀ S : Finset A,
      (∀ x ∈ S, log (height x) ≤ h) →
      ∃ p : ℕ, p.Prime ∧ K + (b + ε * h) < log (p : ℝ) ∧
        (p : ℝ) + 1 ≤ C * exp (b + ε * h) ∧
        S.card ≤ 2 * (S.filter fun x => ¬ p ∣ F x).card := by
  obtain ⟨r, hr⟩ := exists_nat_gt ((n : ℝ) / ε)
  have hr₁ : 1 ≤ r := Nat.succ_le_of_lt (by exact_mod_cast
    (show (0 : ℝ) < r from (by positivity : 0 ≤ (n : ℝ) / ε).trans_lt hr))
  have hn := ((div_lt_iff₀ he).mp hr).le
  refine ⟨(2 ^ (2 * r + 1) * 2 + 1) * exp K, by positivity, ?_⟩
  intro h b hh hb S hs
  let L := exp (K + (b + ε * h))
  have hK := g.nonneg.trans_lt hk
  have hL : 1 < L := Real.one_lt_exp_iff.mpr (by positivity)
  let m := ⌈L⌉₊
  have hm : 1 < m := by exact_mod_cast (hL.trans_le (Nat.le_ceil L))
  have hm₀ : 0 < (m : ℝ) := (zero_lt_one.trans hL).trans_le (Nat.le_ceil L)
  have hm' : K + (b + ε * h) ≤ log (m : ℝ) := by
    rw [← exp_le_exp, exp_log hm₀]
    exact Nat.le_ceil L
  have ha (x : A) (hx : x ∈ S) : 0 < F x ∧ F x ≤ m ^ r := by
    refine ⟨g.pos x, ?_⟩
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr₁
    have hr₀ := Nat.cast_nonneg (α := ℝ) r
    have hlog : log (F x) ≤ log ((m : ℝ) ^ r) := by
      rw [log_pow]
      linarith only [mul_le_mul_of_nonneg_left hm' hr₀, hk, g.upper x,
        mul_le_mul_of_nonneg_right hn hh, mul_le_mul_of_nonneg_right hr' hK.le,
        mul_nonneg hr₀ hb, mul_le_mul_of_nonneg_left (hs x hx) (Nat.cast_nonneg (α := ℝ) n)]
    have hv := (log_le_log_iff (by exact_mod_cast g.pos x : (0 : ℝ) < F x)
      (pow_pos hm₀ r)).mp hlog
    exact_mod_cast hv
  obtain ⟨p, hp, hlo, hhi, hcard⟩ := BoxMoments.Support.good_prime S F hm ha
  refine ⟨p, hp, hm'.trans_lt (log_lt_log hm₀ (by exact_mod_cast hlo)), ?_, hcard⟩
  have hceil : (m : ℝ) ≤ 2 * L := by
    linarith only [hL, Nat.ceil_lt_add_one (show 0 ≤ L from (exp_pos _).le)]
  have hcast : (p : ℝ) ≤ 2 ^ (2 * r + 1) * m := by exact_mod_cast hhi
  rw [mul_assoc, ← exp_add]
  change (p : ℝ) + 1 ≤ _ * L
  linarith only [hL, hcast, mul_le_mul_of_nonneg_left hceil
    (by positivity : (0 : ℝ) ≤ 2 ^ (2 * r + 1))]

/-- Transfer a bound on the retained residue classes to all arguments. -/
theorem Growth.cover (g : Growth height F n) {ε : ℝ} (he : 0 < ε)
    {K : ℝ} (hk : g.cost < K) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h b : ℝ, 0 ≤ h → 0 ≤ b → ∀ S : Finset A,
      (∀ x ∈ S, log (height x) ≤ h) →
      (∀ p : ℕ, p.Prime → K + (b + ε * h) < log (p : ℝ) →
        (S.filter fun x => ¬ p ∣ F x).card ≤ M * (p + 1)) →
      (S.card : ℝ) ≤ C * exp (b + ε * h) := by
  obtain ⟨C, hC, h⟩ := g.half he hk
  refine ⟨2 * (M + 1) * C, by positivity, fun u b hu hb S hs hbound => ?_⟩
  obtain ⟨p, hp, hlo, hhi, hcard⟩ := h u b hu hb S hs
  have h₀ := hcard.trans (Nat.mul_le_mul_left _ (hbound p hp hlo))
  have h₁ : (S.card : ℝ) ≤ 2 * (M * ((p : ℝ) + 1)) := by exact_mod_cast h₀
  calc
    _ ≤ 2 * ((M + 1) * (C * exp (b + ε * u))) :=
      h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        hhi (by positivity) (by positivity)) (by norm_num))
    _ = _ := by ring

end BeyondBox.RadicalBound
