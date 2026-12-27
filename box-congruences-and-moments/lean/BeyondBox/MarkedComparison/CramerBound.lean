module

public import BeyondBox.MarkedComparison.HarmonicPrime

/-!
# Elementary upper bounds for the Cramer factor and reciprocal totients
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

theorem cramer_mono {S T : Finset ℕ} (ht : ∀ q ∈ T, q.Prime) (hs : S ⊆ T) :
    cramer S ≤ cramer T := by
  have hi : 1 ≤ cramer (T \ S) := by
    unfold cramer
    apply one_le_prod₀
    intro q h
    have hq := ht q (mem_sdiff.mp h).1
    have hl : (1:ℝ) < q := by exact_mod_cast hq.one_lt
    rw [le_div_iff₀ (by linarith : (0:ℝ) < q - 1)]
    linarith
  refine (le_mul_of_one_le_left (cramer_nonneg fun _ h => ht _ (hs h)) hi).trans_eq ?_
  exact prod_sdiff hs

private theorem cramer_step {t : ℝ} (ht : 1 ≤ t) :
    (t+1)/(t+1-1) * (2 * t / (t+1)) =
    2 * (t+1) / (t+1+1) * (1 + (t+1)⁻¹) := by
  have h : 0 < t := by linarith
  rw [add_sub_cancel_right]
  field_simp

private theorem cramer_compare {w : ℕ} (hw : 1 ≤ w) :
    cramer (small w) ≤ 2 * (w:ℝ) / (w+1) * squarefreeMass (small w) := by
  induction w,hw using Nat.le_induction with
  | base =>
    have he : small 1 = ∅ := by
      ext p
      simp only [small_mem,notMem_empty,iff_false]
      exact fun h => h.1.one_lt.not_ge h.2
    norm_num [he, cramer, squarefreeMass,modulus]
  | succ w hw ih =>
    have ht : (1:ℝ) ≤ w := by exact_mod_cast hw
    have hp (q : ℕ) : q ∈ small (w+1) ↔ q = w+1 ∧ (w+1).Prime ∨ q ∈ small w := by
      rw [small_mem,small_mem]
      constructor
      · rintro ⟨hq,hu⟩
        rcases eq_or_lt_of_le hu with he | he
        · exact Or.inl ⟨he,he ▸ hq⟩
        · exact Or.inr ⟨hq,Nat.lt_succ_iff.mp he⟩
      · rintro (⟨rfl,hq⟩ | ⟨hq,hu⟩)
        · exact ⟨hq,le_rfl⟩
        · exact ⟨hq,by omega⟩
    have hn : w+1 ∉ small w := fun h => (Nat.not_succ_le_self w) (small_mem.mp h).2
    have hz : 0 ≤ squarefreeMass (small w) := sum_nonneg fun _ _ => by positivity
    by_cases he : (w+1).Prime
    · have hs : small (w+1) = insert (w+1) (small w) := by ext p; simp [hp,he]
      rw [hs,squarefreeMass_insert hn,cramer,prod_insert hn,Nat.cast_add,Nat.cast_one]
      refine (mul_le_mul_of_nonneg_left ih (show 0 ≤
        ((w:ℝ)+1)/(w+1-1) by rw [add_sub_cancel_right]; positivity)).trans_eq ?_
      rw [← mul_assoc,cramer_step ht,mul_assoc]
    · have hs : small (w+1) = small w := by ext p; simp [hp,he]
      rw [hs,Nat.cast_add,Nat.cast_one]
      refine ih.trans (mul_le_mul_of_nonneg_right ?_ hz)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

/-- A fully elementary substitute for the Mertens upper bound. -/
theorem cramer_le {w : ℕ} (hw : 1 < w) : cramer (small w) ≤ 4 * (1 + 4 * log w) := by
  have he : 2 * (w:ℝ) / (w+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hn : 0 ≤ squarefreeMass (small w) := sum_nonneg fun _ _ => by positivity
  exact (cramer_compare hw.le).trans ((mul_le_mul he (squarefreeMass_le hw) hn
    (by norm_num)).trans_eq (by ring))

theorem totient_inv {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ)⁻¹ = cramer n.primeFactors * (n:ℝ)⁻¹ := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) := Nat.prime_of_mem_primeFactors h
  have hb : 0 < ∏ p ∈ n.primeFactors, ((p:ℝ)-1) :=
    prod_pos fun p h => sub_pos.mpr (by exact_mod_cast (hp p h).one_lt)
  have he : (n.totient:ℝ) * ∏ p ∈ n.primeFactors, (p:ℝ) =
      (n:ℝ) * ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, Nat.totient_mul_prod_primeFactors,
      Nat.cast_mul,Nat.cast_prod]
    exact congrArg ((n:ℝ) * ·) (prod_congr rfl fun p h => by
      rw [Nat.cast_sub (hp p h).one_lt.le,Nat.cast_one])
  have ht : 0 < (n.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [cramer,prod_div_distrib]
  field_simp
  linarith

theorem totient_inv_sum {N : ℕ} (hN : 1 < N) :
    ∑ n ∈ Icc 1 N, (n.totient : ℝ)⁻¹ ≤ 4 * (1 + 4 * log N) * (1 + log N) := by
  have hh : ∑ n ∈ Icc 1 N, (n:ℝ)⁻¹ ≤ 1 + log N := by
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
  calc
    _ ≤ ∑ n ∈ Icc 1 N, cramer (small N) * (n:ℝ)⁻¹ := by
      refine sum_le_sum fun n hn => ?_
      rw [totient_inv (mem_Icc.mp hn).1]
      refine mul_le_mul_of_nonneg_right (cramer_mono small_prime ?_) (by positivity)
      intro p hp
      exact small_mem.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp hn).2⟩
    _ ≤ _ := by
      rw [← mul_sum]
      have := log_natCast_nonneg N
      exact mul_le_mul (cramer_le hN) hh (sum_nonneg fun _ _ => by positivity) (by positivity)

end BeyondBox.MarkedComparison
