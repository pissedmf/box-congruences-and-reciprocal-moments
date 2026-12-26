module

public import BeyondBox.Intervals.Primitive

/-!
# From one-sided counts to a uniform law for half-open intervals
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

variable {S : ℕ → ℝ}

def All (x : ℝ) (S : ℕ → ℝ) := ∀ K : ℝ, 0 < K → Controls x (fun N => K*S N)

theorem zero_hits (N : ℕ) (x : ℝ) : pair N 0 0 x = 0 := by
  unfold pair totalHits
  exact sum_eq_zero fun i _ => by simp [hit,inside]

theorem All.endpoint (h : All x S) (a : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p⁻¹ ≤ S N → |a*p| ≤ 1/4 →
      |integralCount N x (a*p)/(N^2*p) - a/2| < ε := by
  by_cases ha : a = 0
  · subst a
    exact Eventually.of_forall fun N p _ _ _ => by simp [integralCount,zero_hits,he]
  have hp := abs_pos.mpr ha
  let neg := decide (a < 0)
  have hg := h |a|⁻¹ (by positivity) neg (ε/|a|) (by positivity)
  filter_upwards [hg,eventually_gt_atTop 0] with N hn hN p hq hs hh
  rw [abs_mul,abs_of_pos hq] at hh
  have hi := hn (|a| *p) (by positivity) hh (by rw [mul_inv]; gcongr)
  rw [lt_div_iff₀ hp] at hi
  have hx : integralCount N x (a*p)/(N^2*p) - a/2 =
      (C neg N (|a| *p) x / (N^2*(|a| *p)) - 1/2)*a := by
    have h₀ : 0 < (N:ℝ) := by positivity
    rcases lt_or_gt_of_ne ha with h' | h'
    · simp only [integralCount,ite_eq_right (mul_neg_of_neg_of_pos h' hq).not_ge,
        C,left,neg,decide_eq_true h',↓reduceIte,abs_of_neg h',neg_mul,neg_neg]
      field_simp
    simp only [integralCount,ite_eq_left (mul_pos h' hq).le,C,left,neg,decide_eq_false h'.not_gt,
      Bool.false_eq_true,↓reduceIte,abs_of_pos h']
    field_simp
  rw [hx,abs_mul]
  exact hi

theorem All.half_open (h : All x S) (hab : a ≤ b) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, 0 < p → p⁻¹ ≤ S N → |a*p| ≤ 1/4 → |b*p| ≤ 1/4 →
      |pair N (a*p) ((b-a)*p) x/(N^2*p) - (b-a)/2| < ε := by
  filter_upwards [h.endpoint a (half_pos he),h.endpoint b (half_pos he)]
    with N ha hb p hp hs hl hu
  have hx := ha p hp hs hl
  have hy := hb p hp hs hu
  rw [sub_mul,signed hl hu (mul_le_mul_of_nonneg_right hab hp.le),sub_div]
  rw [abs_lt] at hx hy ⊢
  constructor <;> linarith

end Spectrum

end BeyondBox.Pairs
