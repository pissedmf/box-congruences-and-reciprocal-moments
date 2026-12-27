module

public import BeyondBox.Grids.Primes
public import Mathlib.Tactic.FieldSimp

/-!
# A supply of distinct auxiliary primes from elementary Chebyshev estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Real Filter Pairs.Correlation.Grids

/-- The only uniform prime threshold needed for a moving interval. -/
def PrimeThreshold (T : ℝ) : Prop :=
  ∀ P : ℕ, T ≤ P → (P : ℝ) ≤ (primes P).card * log (8 * P)

theorem prime_threshold : ∀ᶠ T : ℝ in atTop, PrimeThreshold T := by
  obtain ⟨P,hP⟩ := eventually_atTop.1 prime_lower
  filter_upwards [eventually_ge_atTop (P : ℝ)] with T hT n hn
  exact hP n (by exact_mod_cast hT.trans hn)

/-- A prime on the scale of the number of children divided by T^20. -/
structure Suitable (T M : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  large : T < p
  lower : M ≤ p * T^20
  upper : p * T^20 ≤ 16 * M

variable {T M : ℝ}

theorem after_deletion {A B : ℝ} (hT : 100 ≤ T) (hl : T^25 ≤ M)
    (h : M ≤ A*T^21) (he : A ≤ B+2) :
    T ≤ B ∧ M ≤ B*T^22 := by
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have h₂ : T^2 ≤ A := by
    apply le_of_mul_le_mul_right _ (show 0 < T^21 by positivity)
    calc
      _ = T^23 := by ring
      _ ≤ T^25 := pow_le_pow_right₀ ht (by decide)
      _ ≤ _ := hl.trans h
  have hb : T ≤ B := by nlinarith
  refine ⟨hb,h.trans ?_⟩
  rw [show T^22 = T * T^21 by ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- The two previously chosen primes, if any, are removed before averaging. -/
theorem supply (hT : 100 ≤ T) (hP : PrimeThreshold T) (hl : T^25 ≤ M)
    (hm : log (16*M) ≤ T) (a b : ℕ) :
    ∃ A : Finset ℕ, T ≤ (A.card : ℝ) ∧ M ≤ A.card * T^22 ∧
    ∀ p ∈ A, Suitable T M p ∧ p ≠ a ∧ p ≠ b := by
  have ht : 1 ≤ T := by linarith
  have ht' : 0 < T := by linarith
  have hm' : 0 < M := (by positivity : 0 < T^25).trans_le hl
  let P := ⌈M / T^20⌉₊
  let A := primes P \ {a,b}
  have hw : T ≤ M / T^20 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ ht (by decide)) hl
  have hp : T ≤ (P : ℝ) := hw.trans (Nat.le_ceil _)
  have hp' : 0 < (P : ℝ) := ht'.trans_le hp
  have hu : (P : ℝ) ≤ 2*(M / T^20) := by
    have e : (P : ℝ) < M / T^20 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hu' : (P : ℝ)*T^20 ≤ 2*M := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hu
    exact hu
  have hlog : log (8*(P : ℝ)) ≤ T := by
    have h1 : 1 ≤ T^20 := one_le_pow₀ ht
    have h2 := le_mul_of_one_le_right hp'.le h1
    exact (log_le_log (by positivity) (by linarith : 8*(P:ℝ) ≤ 16*M)).trans hm
  have he : ((primes P).card : ℝ) ≤ A.card + (2 : ℝ) := by
    have hcard : (primes P).card ≤ A.card + 2 := by
      refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ?_ _)
      by_cases h : a = b <;> simp [h]
    exact_mod_cast hcard
  have hbound : M ≤ (primes P).card*T^21 := by
    have h₁ := (hP P hp).trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
    have h₂ : M / T^20 ≤ (primes P).card * T := (Nat.le_ceil _).trans h₁
    rw [div_le_iff₀ (by positivity),mul_assoc, ← pow_succ'] at h₂
    exact h₂
  obtain ⟨ha,hb⟩ := after_deletion hT hl hbound he
  refine ⟨A,ha,hb,?_⟩
  intro p h
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
  obtain ⟨pp,pl,pu⟩ := Pairs.Correlation.Grids.prime_mem h₁
  have l : (P:ℝ) < p := by exact_mod_cast pl
  have u : (p:ℝ) ≤ 8*P := by exact_mod_cast pu
  simp only [mem_insert,mem_singleton,not_or] at h₂
  refine ⟨⟨pp,hp.trans_lt l,?_,?_⟩,h₂⟩
  · exact (div_le_iff₀ (by positivity)).mp ((Nat.le_ceil _).trans l.le)
  · refine (mul_le_mul_of_nonneg_right u (by positivity)).trans ?_
    rw [mul_assoc]
    linarith

end BeyondBox.SquareTail
