module

public import BeyondBox.MarkedComparison.EulerLimit
public import BeyondBox.MarkedComparison.Designated

/-!
# Removal of the Euler cutoff in a designated-prime interval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Filter

theorem tail_bound {w n : ℕ} {s : ℤ} (hw : 1 ≤ w) (hn : 0 < n*s.natAbs)
    (hsmall : displacement w (n*s.natAbs) ≤ 1/2) :
    |model (small w) s n - integerWeight s n| ≤
      cramer (small w) * (2 * displacement w (n*s.natAbs)) := by
  apply le_of_tendsto ((tendsto_const_nhds (x := model (small w) s n)).sub (model_limit hn)).abs
  filter_upwards [eventually_ge_atTop w] with r hr
  have hb := hr.trans (Nat.le_add_left r (n*s.natAbs))
  rw [abs_sub_comm, split_model hb]
  have hm := model_mem small_prime s n (S := small w)
  have he := tail_sum hw hb hn
  have hp := product_close (fun q => localWeight q (n*s.natAbs)) (he.trans hsmall)
  rw [← mul_sub_one, abs_mul, abs_of_nonneg hm.1]
  exact mul_le_mul hm.2 (hp.trans (mul_le_mul_of_nonneg_left he (by norm_num))) (abs_nonneg _)
    (cramer_nonneg small_prime)

theorem designated_interval {P : Finset ℕ} {s : ℤ} {w d X : ℕ} (j : ℕ)
    (hd : 0 < d) (hs : 0 < s.natAbs) (hsw : s.natAbs ≤ w)
    (hP : ∀ p ∈ P, p.Prime ∧ w < p ∧ d*p ≤ X)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2) :
    |∑ p ∈ P, (sift (small w) s (d*p) - integerWeight s (d*p))| ≤
      sieveError P (small w) d s j w +
      P.card * (cramer (small w) * (2 * displacement w (X*s.natAbs))) := by
  have hw : 1 ≤ w := Nat.le_trans hs hsw
  have hp (p : ℕ) (h : p ∈ P) : p.Coprime s.natAbs := by
    exact (hP p h).1.coprime_iff_not_dvd.mpr fun hdv =>
      (hP p h).2.1.not_ge ((Nat.le_of_dvd hs hdv).trans hsw)
  have hf (p : ℕ) (h : p ∈ P) (q : ℕ) (hq : q ∈ small w) : ¬ q ∣ p := by
    intro hdv
    have he := ((hP p h).1.dvd_iff_eq (small_prime q hq).ne_one).mp hdv
    exact (hP p h).2.1.not_ge (he ▸ (small_mem.mp hq).2)
  have hS (q : ℕ) (hq : q.Prime) (h : q ∣ s.natAbs) :=
    small_mem.mpr ⟨hq, (Nat.le_of_dvd hs h).trans hsw⟩
  have ha := sift_to_finite d j small_prime hw (fun _ h => (small_mem.mp h).2) hS hp hf
  let F p := model (small w) s (d*p)
  rw [sum_sub_distrib, ← sub_add_sub_cancel _ (∑ p ∈ P, F p)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [sum_sub_distrib] using ha
  · rw [← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p h => ?_)
    have hn : 0 < d*p*s.natAbs := Nat.mul_pos (Nat.mul_pos hd (hP p h).1.pos) hs
    have hm : displacement w (d*p*s.natAbs) ≤ displacement w (X*s.natAbs) := by
      unfold displacement
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine add_le_add ?_ le_rfl
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hn)
        (by exact_mod_cast Nat.mul_le_mul_right s.natAbs (hP p h).2.2)) (Real.log_nonneg (by norm_num))
    exact (tail_bound hw hn (hm.trans hδ)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by norm_num)) (cramer_nonneg small_prime))

end BeyondBox.MarkedComparison
