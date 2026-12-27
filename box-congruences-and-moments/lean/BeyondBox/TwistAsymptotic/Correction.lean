module

public import BeyondBox.TwistAsymptotic.RankOne
public import BeyondBox.TwistAsymptotic.Limits

/-!
# The finite Möbius correction with an explicit exceptional count
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

open scoped ArithmeticFunction.Moebius

private theorem row_error {w b : ℕ} {S : ℕ → Finset ℚ}
    (hsub : ∀ k : ℕ, 0 < k → S k ⊆ S 1) :
    |moebiusTotal b (fun k => (S k).card) -
      (w : ℝ) * (if (S 1).Nonempty then 1 else 0)| ≤
        ((b : ℝ) + w) * (S 1).card := by
  have hsum : |moebiusTotal b (fun k => (S k).card)| ≤ (b : ℝ) * (S 1).card := by
    unfold moebiusTotal
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    calc
      _ ≤ ∑ _k ∈ Ioc 0 b, ((S 1).card : ℝ) := by
        apply sum_le_sum
        intro k hk
        have hm : |(μ k : ℝ)| ≤ 1 := by
          exact_mod_cast (abs_moebius_le_one (n := k))
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (S k).card)]
        refine le_trans (mul_le_of_le_one_left (by positivity) hm) ?_
        exact_mod_cast card_le_card (hsub k (mem_Ioc.mp hk).1)
      _ = _ := by simp
  rw [add_mul]
  refine le_trans (abs_sub _ _) (add_le_add hsum ?_)
  split
  · rename_i hs
    rw [mul_one, abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast card_pos.mpr hs)
  · rw [mul_zero, abs_zero]
    positivity

/-- Data for the nonexceptional twists. The discarded rows account for
small d, larger torsion and independent-pair exceptions. -/
def LineRows (w : ℕ) (c C : ℝ) (D E : Finset ℕ) (S : ℕ → ℕ → Finset ℚ) : Prop :=
  E ⊆ D ∧ (∀ d ∈ D, ∀ k : ℕ, 0 < k → S k d ⊆ S 1 d) ∧
    ∀ d ∈ D, d ∉ E → (S 1 d).Nonempty →
      0 ≤ Real.log d ∧ floorThreshold c C < Real.log d ∧
        ∃ h : ℝ, 0 < h ∧ Real.log d / 8 - C ≤ h ∧
          Nonempty (FreeLine w (c * Real.log d) h (fun k => S k d))

theorem finite_correction {w : ℕ} {c C : ℝ} {D E : Finset ℕ} {S : ℕ → ℕ → Finset ℚ}
    (hc : 0 < c) (h : LineRows w c C D E S) :
    |moebiusTotal (cap c) (fun k => directions D (S k)) - (w : ℝ) * twists D (S 1)| ≤
      ((cap c : ℝ) + w) * directions E (S 1) := by
  let f (d : ℕ) := moebiusTotal (cap c) (fun k => (S k d).card) -
    (w : ℝ) * (if (S 1 d).Nonempty then 1 else 0)
  have hzero (d : ℕ) (hd : d ∈ D) (hne : d ∉ E) : f d = 0 := by
    by_cases hs : (S 1 d).Nonempty
    · obtain ⟨hL, hl, h₀, hh, hf, ⟨g⟩⟩ := h.2.2 d hd hne hs
      have he := g.inversion (mul_nonneg hc.le hL) hh hs (lastIndex_le_cap hc hL hh hf hl)
      unfold f
      rw [ite_eq_left hs, mul_one, he, sub_self]
    · have hnil : S 1 d = ∅ := not_nonempty_iff_eq_empty.mp hs
      have hk (k : ℕ) (hp : k ∈ Ioc 0 (cap c)) : S k d = ∅ :=
        subset_empty.mp (hnil ▸ h.2.1 d hd k (mem_Ioc.mp hp).1)
      unfold f moebiusTotal
      rw [ite_eq_right hs, mul_zero, sub_zero]
      exact sum_eq_zero fun k hp => by simp [hk k hp]
  have heq : moebiusTotal (cap c) (fun k => directions D (S k)) -
      (w : ℝ) * twists D (S 1) = ∑ d ∈ E, f d := by
    rw [sum_subset h.1 hzero]
    unfold f moebiusTotal twists directions
    simp_rw [mul_sum]
    rw [sum_comm, sum_sub_distrib]
  rw [heq, directions, mul_sum]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun d hd =>
    row_error (w := w) (b := cap c) (S := fun k => S k d) (h.2.1 d (h.1 hd)))

/-- In particular the only multiplier in the first interval is one. -/
theorem first_interval {w : ℕ} {c C : ℝ} {D E : Finset ℕ} {S : ℕ → ℕ → Finset ℚ}
    (hc : 1 / 8 ≤ c) (hc' : c < 1 / 2) (h : LineRows w c C D E S) :
    |directions D (S 1) - (w : ℝ) * twists D (S 1)| ≤
      (1 + (w : ℝ)) * directions E (S 1) := by
  have hi : Ioc 0 (1 : ℕ) = {1} := by ext k; simp only [mem_Ioc, mem_singleton]; omega
  simpa [moebiusTotal, cap_one hc hc', hi, moebius_apply_one] using
    finite_correction (show 0 < c by linarith) h

end BeyondBox.TwistAsymptotic
