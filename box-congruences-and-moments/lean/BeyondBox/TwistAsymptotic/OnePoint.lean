module

public import BeyondBox.TwistAsymptotic.Short

/-!
# One-point logarithm at the moving cutoff
-/

@[expose] public section

noncomputable section

open Finset Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

def N (A B : ℤ) (height : ℕ → ℚ → ℝ) (C α X : ℝ) : ℝ :=
  twists (positiveTwists X) (pointRows A B height C α X)

def directionCount (A B : ℤ) (height : ℕ → ℚ → ℝ) (C α X : ℝ) : ℝ :=
  directions (positiveTwists X) (pointRows A B height C α X)

variable {A B : ℤ} {R : Finset ℚ} {height : ℕ → ℚ → ℝ} {n j : ℕ} {C K α : ℝ}

theorem N_mono (g : HeightData A B height C) {α' : ℝ} (hle : α ≤ α') (X : ℝ) :
    N A B height C α X ≤ N A B height C α' X :=
  twists_mono fun _ hd => pointRows_mono g hd hle

/-- Exact main term in the full short range, conditional on the indicated
directional counts, uniform surface bound and canonical-height facts.
The endpoint does not require a surface saving at equality. -/
theorem one_point (g : HeightData A B height C)
    (hs : SimpleRoots A B) (hR : RootSet A B R) (hsal : SalbergerBound A B)
    (hdir : ∀ t : ℝ, 0 < t → t ≤ 1 / 88 →
      Tendsto (fun X => directionCount A B height C t X / mainScale (n + 1) X) atTop
        (𝓝 (((R.card + 1 : ℕ) : ℝ) * K * poly (n + 1) j (4 * t))))
    (hα : 0 < α) (ha : α ≤ 1 / 88) :
    Tendsto (fun X => N A B height C α X / mainScale (n + 1) X) atTop
      (𝓝 (K * poly (n + 1) j (4 * α))) := by
  refine endpoint_transfer (N := N A B height C) hα (by positivity) (hdir α hα ha) ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => count_lower hR fun _ hd => pointRows_eligible g hR hd
  · exact fun _ _ h => Eventually.of_forall (N_mono g h.le)
  · intro t ht ht'
    exact interior_asymptotic ht (ht'.trans_le ha) hs hR hsal
      (Eventually.of_forall fun _ _ hd => pointRows_eligible g hR hd)
      (point_shortRange g ht) (hdir t ht (ht'.le.trans ha))

/-- The denominator factor supplies a further logarithm for every fixed
positive shift, regardless of how large the shift is. -/
theorem comparison_diverges (g : HeightData A B height C)
    (hs : SimpleRoots A B) (hR : RootSet A B R) (hsal : SalbergerBound A B)
    (hdir : ∀ t : ℝ, 0 < t → t ≤ 1 / 88 →
      Tendsto (fun X => directionCount A B height C t X / mainScale (n + 1) X) atTop
        (𝓝 (((R.card + 1 : ℕ) : ℝ) * K * poly (n + 1) j (4 * t))))
    (hK : 0 < K) (hα : 0 < α) :
    Tendsto (fun X => N A B height C α X / mainScale n X) atTop atTop := by
  obtain ⟨c, hc, he⟩ := all_positive_lower (N := N A B height C) (n := n) (j := j) hK hα
    (fun _ _ h => Eventually.of_forall (N_mono g h))
    (fun _ ht ha => one_point g hs hR hsal hdir ht ha.le)
  exact extra_log_diverges hc he

private theorem linear_card_bound (k : ℕ) :
    4 * ((k : ℝ) + 2) / 3 < (2 : ℝ) ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k.succ + 2 = (k + 2) + 1 by omega, pow_succ, Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) k]

theorem poly_pos (hn : 0 < n) (hj : j ≤ n + 1) {L : ℝ} (hL : 0 < L) (hu : L ≤ 1 / 2) :
    0 < poly (n + 1) j L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hj' : (j : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hj
  have he : 4 * (j : ℝ) / 3 < (2 : ℝ) ^ (k + 2) := by linarith [linear_card_bound k]
  have hclip : max (3 * L / 4 - 1 / 8) 0 ≤ L / 2 :=
    max_le (by linarith) (by linarith)
  unfold poly
  apply div_pos _ (by exact_mod_cast Nat.factorial_pos _)
  apply sub_pos.mpr
  calc
    _ ≤ 4 * (j : ℝ) / 3 * (L / 2) ^ (k + 2) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) hclip _) (by positivity)
    _ < 2 ^ (k + 2) * (L / 2) ^ (k + 2) := mul_lt_mul_of_pos_right he (by positivity)
    _ = _ := by rw [← mul_pow, show 2 * (L / 2) = L by ring]

theorem ratio_one {F : ℝ → ℝ} (hn : 0 < n) (hj : j ≤ n + 1) (hK : 0 < K)
    (hα : 0 < α) (ha : α ≤ 1 / 8)
    (h : Tendsto (fun X => F X / mainScale (n + 1) X) atTop
      (𝓝 (K * poly (n + 1) j (4 * α)))) :
    Tendsto (fun X => F X / (K * poly (n + 1) j (4 * α) * mainScale (n + 1) X)) atTop
      (𝓝 1) := by
  have hp := mul_pos hK (poly_pos hn hj (show 0 < 4 * α by positivity) (by linarith))
  have ht := h.div_const (K * poly (n + 1) j (4 * α))
  rw [div_self hp.ne'] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro X
  rw [div_div, mul_comm (mainScale (n + 1) X)]

end BeyondBox.TwistAsymptotic
