module

public import BeyondBox.SiftTuples.Brun
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A uniform reciprocal-square tail bound on arbitrary sets of primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

private theorem tail_prefix {w : ℕ} (hw : 0 < w) (N : ℕ) :
    (∑ n ∈ range (N+1), if w < n then 1 / (n:ℝ)^2 else 0) + (1:ℝ) / (max w N : ℕ) ≤
      1 / (w:ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    by_cases hn : w < N + 1
    · have hN : w ≤ N := Nat.le_of_lt_succ hn
      rw [max_eq_right hN] at ih
      rw [ite_eq_left hn, max_eq_right hn.le, Nat.cast_succ, add_assoc]
      have hx : (0:ℝ) < N := by exact_mod_cast hw.trans_le hN
      refine le_trans (add_le_add le_rfl ?_) ih
      field_simp
      nlinarith
    · have hN := le_of_not_gt hn
      rw [max_eq_left ((Nat.le_succ N).trans hN)] at ih
      rwa [ite_eq_right hn, max_eq_left hN, add_zero]

theorem square_tail_filter (S : Finset ℕ) {w : ℕ} (hw : 0 < w) :
    (∑ n ∈ S, if w < n then 1 / (n:ℝ)^2 else 0) ≤ 1 / (w:ℝ) := by
  let m := S.sup id
  have hs : S ⊆ range (m + 1) :=
    fun n h => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) h))
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans <|
    (le_add_of_nonneg_right (by positivity)).trans (tail_prefix hw m)

theorem square_tail {S : Finset ℕ} {w : ℕ} (hw : 0 < w) (h : ∀ p ∈ S, w < p) :
    (∑ p ∈ S, 1 / (p:ℝ)^2) ≤ 1 / (w:ℝ) := by
  exact le_trans (le_of_eq (sum_congr rfl fun p hp => (ite_eq_left (h p hp)).symm))
    (square_tail_filter S hw)

end BeyondBox.SiftTuples
