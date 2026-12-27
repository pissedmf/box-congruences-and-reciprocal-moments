module

public import BeyondBox.TwistParameters.Distribution

/-!
# The slack area cutoff and the local coefficient
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

/-- Reciprocal of the box radius after scaling the homogeneous region to unit
height. The box has radius T L^(1/4), and the scale is T t^(2/n). -/
def ratio (n : ℕ) (L t : ℝ) : ℝ := t ^ (2/(n : ℝ)) / L ^ (1/4 : ℝ)

private lemma root_tail {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 1 ≤ k) :
    min 1 (r^k) ≤ r ^ (1/4 : ℝ) := by
  rcases le_total 1 r with he | he
  · exact (min_le_left _ _).trans (Real.one_le_rpow he (by norm_num))
  · refine (min_le_right _ _).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr he
      (by linarith [show 1 ≤ (k : ℝ) by exact_mod_cast hk])

/-- Root simplicity gives loss O(min(1,U^(2-n))) at radius U.
A fourth power root yields one bound valid for every candidate t. -/
lemma slack_loss {n : ℕ} {L t : ℝ} (hn : 6 ≤ n) (hL : 1 ≤ L) (ht : 1 ≤ t) :
    t ^ (4/(n : ℝ)) * min 1 (ratio n L t ^ (n-2)) ≤
      t ^ (3/4 : ℝ) * L ^ (-(1/16) : ℝ) := by
  have hp : 0 < t := by linarith
  have hl : 0 < L := by linarith
  have hr : 0 < ratio n L t := by unfold ratio; positivity
  refine (mul_le_mul_of_nonneg_left (root_tail hr (show 1 ≤ n-2 by omega))
    (show 0 ≤ t ^ (4 / (n : ℝ)) by positivity)).trans ?_
  rw [ratio, Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hp.le, ← Real.rpow_mul hl.le, ← mul_div_assoc,
    ← Real.rpow_add hp, show (1/4 : ℝ) * (1/4) = 1/16 by norm_num,
    Real.rpow_neg hl.le, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le ht
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  field_simp
  linarith

/-- The physical real area in a slack test is T² times A s. Only the
circle-tail estimate and the untruncated homogeneous area enter. -/
theorem Approx.slack {D : Strata} {n : ℕ} {L V : ℝ} {A : ℕ → ℝ}
    (hn : 6 ≤ n) (hL : 1 ≤ L)
    (hfull : ∀ t : ℕ, D.integral t = D.mass t * (V * (t : ℝ) ^ (4/(n : ℝ))))
    (hA : ∀ s : ℕ, 0 < s → |A s| ≤ D.cap * (s : ℝ) ^ (4/(n : ℝ)))
    (htail : ∀ t : ℕ, 0 < t →
      |A t - V * (t : ℝ) ^ (4/(n : ℝ))| ≤
        D.cap * (t : ℝ) ^ (4/(n : ℝ)) * min 1 (ratio n L t ^ (n-2))) :
    Approx D (fun s t => D.mass t * A s) L (1/16) := by
  have hc := D.cap_pos
  have hn' : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  constructor
  · intro s t hd
    rcases eq_or_ne t 0 with rfl | ht
    · simp [D.zero]
    have hs := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,ht⟩)
    have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht
    have hst : (s : ℝ) ^ (4/(n : ℝ)) ≤ (t : ℝ) ^ (3/4 : ℝ) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr
        (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hd)) (by positivity)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le ht'
        ((div_le_iff₀ hn0).mpr (by linarith))
    rw [abs_mul, abs_of_nonneg (D.nonneg _), mul_comm D.cap (D.mass t), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hA _ hs).trans
      (mul_le_mul_of_nonneg_left hst hc.le)) (D.nonneg _)
  · intro t _
    rw [hfull, ← mul_sub, abs_mul, abs_of_nonneg (D.nonneg _)]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [D.zero]
    have hp := Nat.pos_of_ne_zero ht
    have he := slack_loss hn hL (show 1 ≤ (t : ℝ) by exact_mod_cast hp)
    refine (mul_le_mul_of_nonneg_left (htail _ hp) (D.nonneg t)).trans ?_
    have hm := mul_le_mul_of_nonneg_left he
      (mul_nonneg hc.le (D.nonneg t))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hm

lemma slack_weight (D : Strata) (A : ℕ → ℝ) (e : ℕ × ℕ) :
    weight (fun s t => D.mass t * A s) e = A e.1 * D.rho (e.1 * e.2) := by
  rw [weight, Strata.rho, ← tsum_mul_left]
  apply tsum_congr
  intro t
  simp [mul_ite, mul_comm]

end BeyondBox.TwistParameters
