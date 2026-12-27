module

public import BeyondBox.MarkedComparison.EulerFactors

/-!
# The full integer weight as the limit of the truncated products
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

theorem product_close {T : Finset ℕ} (f : ℕ → ℝ)
    (h : ∑ q ∈ T, |f q - 1| ≤ 1/2) :
    |∏ q ∈ T, f q - 1| ≤ 2 * ∑ q ∈ T, |f q - 1| := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [sum_insert hq] at h
    have hi := ih (by linarith [abs_nonneg (f q - 1)])
    have hp : |∏ r ∈ T, f r| ≤ 2 := by
      simpa using (abs_add_le (∏ r ∈ T, f r - 1) 1).trans
        (show |∏ r ∈ T, f r - 1| + |(1:ℝ)| ≤ 2 by rw [abs_one]; linarith [abs_nonneg (f q - 1)])
    rw [prod_insert hq, sum_insert hq,
      show f q * (∏ r ∈ T, f r) - 1 =
        (∏ r ∈ T, f r) * (f q - 1) + ((∏ r ∈ T, f r) - 1) by ring, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ hi)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

theorem model_mem {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime) (s : ℤ) (n : ℕ) :
    model S s n ∈ Set.Icc (0:ℝ) (cramer S) := by
  by_cases h : n.Coprime s.natAbs
  · rw [model_eq hs h]
    have hd (q : ℕ) (hq : q ∈ active S n s) := density_mem (hs q (mem_filter.mp hq).1)
    have hp (q : ℕ) (hq : q ∈ active S n s) := sub_nonneg.mpr (hd q hq).2
    exact ⟨mul_nonneg (cramer_nonneg hs) (prod_nonneg hp),
      mul_le_of_le_one_right (cramer_nonneg hs) (prod_le_one₀ hp fun q hq =>
        sub_le_self _ (hd q hq).1)⟩
  · simp only [model, ite_eq_right h]
    exact ⟨le_rfl, cramer_nonneg hs⟩

theorem split_model {w b : ℕ} (hb : w ≤ b) (s : ℤ) (n : ℕ) :
    model (small b) s n = model (small w) s n *
      ∏ q ∈ small b \ small w, localWeight q (n*s.natAbs) := by
  unfold model
  split
  · rw [mul_comm (∏ q ∈ small w, localWeight q (n*s.natAbs)), prod_sdiff (small_mono hb)]
  · exact (zero_mul _).symm

/-- Beyond n|s| all new factors lie in [0,1], so this infimum is the Euler product. -/
def integerWeight (s : ℤ) (n : ℕ) : ℝ :=
  ⨅ r : ℕ, model (small (n*s.natAbs + r)) s n

private theorem model_antitone {s : ℤ} {n : ℕ} (hn : 0 < n*s.natAbs) :
    Antitone (fun r : ℕ => model (small (n*s.natAbs + r)) s n) := by
  intro a b hab
  dsimp only
  rw [split_model (Nat.add_le_add_left hab (n*s.natAbs))]
  apply mul_le_of_le_one_right (model_mem small_prime s n).1
  have hl (q : ℕ) (hq : q ∈ small (n*s.natAbs+b) \ small (n*s.natAbs+a)) :
      localWeight q (n*s.natAbs) ∈ Set.Icc (0:ℝ) 1 := by
    have ht := small_prime q (mem_sdiff.mp hq).1
    have hd : ¬q ∣ n*s.natAbs := fun hd =>
      (mem_sdiff.mp hq).2 (small_mem.mpr ⟨ht, (Nat.le_of_dvd hn hd).trans (Nat.le_add_right _ _)⟩)
    rw [localWeight, ite_eq_right hd]
    have he := density_mem ht
    exact ⟨by nlinarith [he.1,he.2], sub_le_self _ (sq_nonneg _)⟩
  exact prod_le_one₀ (fun q hq => (hl q hq).1) (fun q hq => (hl q hq).2)

theorem model_limit {s : ℤ} {n : ℕ} (hn : 0 < n*s.natAbs) :
    Filter.Tendsto (fun r : ℕ => model (small (n*s.natAbs + r)) s n)
      Filter.atTop (nhds (integerWeight s n)) := by
  apply tendsto_atTop_ciInf (model_antitone hn)
  exact ⟨0, fun _ ⟨_,hz⟩ => hz ▸ (model_mem small_prime s n).1⟩

end BeyondBox.MarkedComparison
