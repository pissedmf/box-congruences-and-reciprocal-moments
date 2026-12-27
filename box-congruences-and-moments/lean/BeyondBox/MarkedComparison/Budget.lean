module

public import BeyondBox.MarkedComparison.EulerFinish

/-!
# Prime interval budgets from absolute progression errors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

def truncation (w j : ℕ) : ℝ :=
  (∑ q ∈ small w, density q) ^ j / (j.factorial : ℝ)

/-- A per-piece error. B is a bound for the prime progression discrepancy
divided by the dyadic scale. -/
def unitError (w j X : ℕ) (s : ℤ) (B : ℝ) : ℝ :=
  cramer (small w) * (B + truncation w j + 2 * displacement w (X*s.natAbs))

theorem truncation_nonneg (w j : ℕ) : 0 ≤ truncation w j := by
  have h := sum_nonneg (s := small w) (f := density) fun q hq =>
    (density_mem (small_prime q hq)).1
  unfold truncation
  positivity

theorem displacement_nonneg {n : ℕ} (w : ℕ) (hn : 0 < n) : 0 ≤ displacement w n := by
  have h := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have ht := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  unfold displacement
  positivity

theorem unitError_nonneg {w j X : ℕ} {s : ℤ} {B : ℝ} (hB : 0 ≤ B)
    (hX : 0 < X*s.natAbs) : 0 ≤ unitError w j X s B :=
  mul_nonneg (cramer_nonneg (S := small w) small_prime)
    (add_nonneg (add_nonneg hB (truncation_nonneg _ _))
      (mul_nonneg (by norm_num) (displacement_nonneg _ hX)))

theorem omitted_le (w d j : ℕ) (s : ℤ) (P : Finset ℕ) :
    omitted P (small w) d s j ≤ P.card * truncation w j := by
  have hs : active (small w) d s ⊆ small w := filter_subset _ _
  have hn : ∀ q ∈ small w, 0 ≤ density q := fun q hq => (density_mem (small_prime q hq)).1
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (sum_nonneg fun q hq => hn q (hs hq))
    (sum_le_sum_of_subset_of_nonneg hs (fun q hq _ => hn q hq)) _

theorem interval_bound {P : Finset ℕ} {s : ℤ} {w d X r j : ℕ} {B : ℝ}
    (hd : 0 < d) (hs : 0 < s.natAbs) (hsw : s.natAbs ≤ w) (hX : 0 < X)
    (hP : ∀ p ∈ P, p.Prime ∧ w < p ∧ d*p ≤ X)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2)
    (hr : P.card ≤ r)
    (hBV : progressionError P d s (w ^ j) ≤ (r : ℝ) * B) :
    |∑ p ∈ P, (sift (small w) s (d*p) - integerWeight s (d*p))| ≤
      (r : ℝ) * unitError w j X s B := by
  have hr' : (P.card : ℝ) ≤ r := by exact_mod_cast hr
  have h₁ := (omitted_le w d j s P).trans (mul_le_mul_of_nonneg_right hr' (truncation_nonneg _ _))
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hBV h₁) (cramer_nonneg (S := small w) small_prime)
  have h₃ := mul_le_mul_of_nonneg_right hr' (mul_nonneg (cramer_nonneg (S := small w) small_prime)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (displacement_nonneg w (Nat.mul_pos hX hs))))
  exact (designated_interval j hd hs hsw hP hδ).trans
    ((add_le_add h₂ h₃).trans_eq (by unfold unitError; ring))

end BeyondBox.MarkedComparison
