module

public import BeyondBox.RandomOscillation.Parameters
public import BeyondBox.RandomOscillation.Blocks

/-!
# A joint exponential envelope for every omission pattern
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.RandomOscillation

namespace Rates

variable {m J : ℕ} {p h b ρ M Δ χ C Q : ℝ} (r : Rates m p h b ρ M Δ χ)

/-- Total number of digit positions in the retained prefix before omissions. -/
def N (J : ℕ) : ℝ := (J : ℝ) * (r.l+1 : ℝ)

lemma N_nonneg (J : ℕ) : 0 ≤ r.N J := by unfold N; positivity

lemma J_le_N (J : ℕ) : (J : ℝ) ≤ r.N J := by
  unfold N
  exact le_mul_of_one_le_right (by positivity) (by simp)

lemma N_natCast (J : ℕ) : ((J * (r.l+1) : ℕ) : ℝ) = r.N J := by
  simp [N]

/-- Logarithmic upper bound, before summing over subsets of blocks. -/
def bound (C : ℝ) (J : ℕ) (Q : ℝ) : ℝ :=
  m * log C - (1-r.z)*h*Q - (12*r.a + 5) * r.N J

lemma many_charges (hC : 1 ≤ C) (hQ : 0 ≤ Q) (hmax : Q ≤ m * r.N J) :
    exp (-r.d * (r.η * J)) ≤ exp (r.bound C J Q) := by
  apply exp_le_exp.mpr
  have hu := mul_le_mul_of_nonneg_right r.charge (Nat.cast_nonneg (α := ℝ) J)
  have hz := mul_nonneg (mul_nonneg r.z_pos.le r.h_pos.le) hQ
  have hm := mul_le_mul_of_nonneg_left hmax r.h_pos.le
  have hc := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (log_nonneg hC)
  unfold bound N at *
  linarith

lemma pattern_bound {s : Finset (Fin J)} {w : ℝ}
    (hC : 1 ≤ C) (hs : (s.card : ℝ) ≤ 2 * r.η * J)
    (hrank : w ≤ C ^ m * M ^ (m * (omissions r.l s).card) * exp (-h*Q))
    (hanti : w ≤ exp (-b * r.N J * log m)) :
    w ≤ exp (r.bound C J Q) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hM : 0 < M := zero_lt_one.trans_le r.M_one
  have hM' := log_nonneg r.M_one
  have ho : ((omissions r.l s).card : ℝ) ≤ 3 * r.η * r.N J :=
    omissions_card_real hs r.overhead
  have hEnt : (m : ℝ) * (omissions r.l s).card * log M ≤ r.N J := by
    have hbudget := mul_le_mul_of_nonneg_right r.entropy (r.N_nonneg J)
    have homit := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ho (Nat.cast_nonneg (α := ℝ) m)) hM'
    linarith
  have hm_pow (n : ℕ) : M ^ n = exp (n * log M) := by
    rw [exp_natCast_mul, exp_log hM]
  rw [← exp_log hc, hm_pow, ← exp_natCast_mul,
    ← exp_add, ← exp_add] at hrank
  push_cast at hrank
  by_cases hw : 0 < w
  · rw [← log_le_iff_le_exp hw] at hrank hanti ⊢
    have hA : log w ≤ m * log C - h * Q + r.N J := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr r.z_small.le)
    have h2 := mul_le_mul_of_nonneg_left hanti r.z_pos.le
    have h3 := mul_le_mul_of_nonneg_right r.power (r.N_nonneg J)
    have h4 := mul_nonneg r.z_pos.le (r.N_nonneg J)
    have h5 := mul_nonneg r.z_pos.le
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (log_nonneg hC))
    unfold bound
    linarith only [h1, h2, h3, h4, h5]
  · exact (le_of_not_gt hw).trans (exp_pos _).le

/-- A single envelope after taking the union over at most `2^J` choices. -/
def envelope (C : ℝ) (J : ℕ) (Q : ℝ) : ℝ :=
  exp (1 + m*log C - (1-r.z)*h*Q - (12*r.a+4) * r.N J)

lemma sum_cost (C : ℝ) (J : ℕ) (Q : ℝ) :
    exp (r.bound C J Q) + 2 ^ J * exp (r.bound C J Q) ≤ r.envelope C J Q := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hpow : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  have hJ : (2 : ℝ)^J ≤ exp J := by
    simpa [← exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) h2 J
  have ha : (1 : ℝ) + 2^J ≤ exp 1 * exp J := by
    have he := mul_le_mul h2 hJ (by positivity) (exp_pos _).le
    linarith
  calc
    _ = (1 + 2^J) * exp (r.bound C J Q) := by ring
    _ ≤ exp 1 * exp J * exp (r.bound C J Q) :=
      mul_le_mul_of_nonneg_right ha (exp_pos _).le
    _ ≤ _ := by
      unfold envelope bound
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith [r.J_le_N J]

end Rates

end BeyondBox.RandomOscillation
