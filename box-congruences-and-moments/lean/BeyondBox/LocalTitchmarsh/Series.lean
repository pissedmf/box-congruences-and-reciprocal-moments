module

public import BeyondBox.LocalTitchmarsh.Mean
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Two-sided bounds for the sum of singular series
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

/-- The fixed contribution from primes dividing the absolute shift. -/
def shiftFactor (k s : ℕ) : ℝ :=
  ∏ p ∈ s.primeFactors, (1 - (p : ℝ)⁻¹) ^ (k - 1)

theorem shiftFactor_pos (k s : ℕ) : 0 < shiftFactor k s := by
  refine prod_pos fun p hp => pow_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)) _
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt

/-- The singular series. Here s is the absolute value of the shift. The prime powers
of q and s enter only via their distinct prime factors. -/
def series (k s q : ℕ) : ℝ :=
  if q.Coprime s then
    qFactor q * shiftFactor k s * ∏' p, aboveFactor (k - 1) 1 (fun t => ¬t ∣ q * s) p
  else 0

theorem series_bounds (k s q : ℕ) :
    (if q.Coprime s then shiftFactor k s else 0) ≤ series k s q ∧
    series k s q ≤ qFactor q * (shiftFactor k s * Real.exp ((k - 1 : ℕ) : ℝ)) := by
  have hq := qFactor_one_le q
  have hs := shiftFactor_pos k s
  have h := (product_tail (k - 1) (N := 1) (by decide) (fun t => ¬t ∣ q * s)).2.2
  simp only [Nat.cast_one, inv_one, mul_one] at h
  have hqs : 0 ≤ qFactor q * shiftFactor k s := mul_nonneg (zero_le_one.trans hq) hs.le
  unfold series
  rw [← mul_assoc]
  split
  · constructor
    · calc
        _ ≤ qFactor q * shiftFactor k s := le_mul_of_one_le_left hs.le hq
        _ ≤ _ := le_mul_of_one_le_right hqs h.1
    · exact mul_le_mul_of_nonneg_left h.2 hqs
  · exact ⟨le_rfl, mul_nonneg hqs (Real.exp_pos _).le⟩

/-- The main term for the whole dyadic block. -/
def sigmaQ (k s Q : ℕ) : ℝ := ∑ q ∈ Ico Q (2 * Q), series k s q

theorem sigmaQ_upper (k s : ℕ) {Q : ℕ} (hQ : 0 < Q) :
    sigmaQ k s Q ≤ (2 * Q : ℕ) * Real.exp 1 *
      (shiftFactor k s * Real.exp ((k - 1 : ℕ) : ℝ)) := by
  refine (sum_le_sum fun q _ => (series_bounds k s q).2).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right (qFactor_mean _ (2 * Q) ?_)
    (mul_nonneg (shiftFactor_pos _ _).le (Real.exp_pos _).le)
  intro q hq
  exact ⟨hQ.trans_le (mem_Ico.mp hq).1, (mem_Ico.mp hq).2.le⟩

/-- The progression sℤ+1. When there is even one admissible modulus, this gives a
uniform lower bound including the short initial dyadic intervals. -/
theorem reduced_block {Q s : ℕ} (hs : 0 < s)
    (hex : ∃ q ∈ Ico Q (2 * Q), q.Coprime s) :
    Q ≤ 2 * (s + 2) * ((Ico Q (2 * Q)).filter fun q => q.Coprime s).card := by
  let A := (Ico Q (2 * Q)).filter fun q => q.Coprime s
  let n := Q / (s + 2)
  let f (i : ℕ) := (Q / s + i + 1) * s + 1
  have hcount : n ≤ A.card := by
    rw [← card_range n]
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' := mem_range.mp hi
      change i < n at hi'
      have hm := Nat.mul_le_mul_right s (show i + 1 ≤ n from hi')
      have hq : Q < (Q / s + 1) * s := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self _)
      have hn : n * (s + 2) ≤ Q := Nat.div_mul_le_self _ _
      have hl := Nat.div_mul_le_self Q s
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · dsimp only [f]
        nlinarith
      · dsimp only [f]
        nlinarith
      · exact (Nat.coprime_mul_right_add_left _ _ _).mpr (Nat.coprime_one_left _)
    · intro i _ j _ he
      exact Nat.add_left_cancel (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hs
        (Nat.add_right_cancel he)))
  have hpos : 0 < A.card := card_pos.mpr (by
    obtain ⟨q, hq, hc⟩ := hex
    exact ⟨q, mem_filter.mpr ⟨hq, hc⟩⟩)
  have hq : Q < (n + 1) * (s + 2) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < s + 2)).mp (Nat.lt_succ_self _)
  have hmult := Nat.mul_le_mul_right (s + 2) (show n + 1 ≤ 2 * A.card by omega)
  change Q ≤ 2 * (s + 2) * A.card
  exact hq.le.trans (hmult.trans_eq (by ring))

theorem sigmaQ_lower (k : ℕ) {Q s : ℕ} (hs : 0 < s)
    (hex : ∃ q ∈ Ico Q (2 * Q), q.Coprime s) :
    (Q : ℝ) * shiftFactor k s ≤ 2 * (s + 2 : ℝ) * sigmaQ k s Q := by
  have hlo : ∑ q ∈ Ico Q (2 * Q), (if q.Coprime s then shiftFactor k s else 0)
      ≤ sigmaQ k s Q := sum_le_sum fun q _ => (series_bounds k s q).1
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hlo
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast reduced_block hs hex)
    (shiftFactor_pos _ _).le

end BeyondBox.LocalTitchmarsh
