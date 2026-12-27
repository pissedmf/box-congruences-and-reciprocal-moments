module

public import BeyondBox.GranvilleCount.Saving

/-!
# Signs and identities forced by a power saving
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped Topology

variable {j : ℕ} {S R U : ℝ → ℝ} {c d : ℝ}

theorem PowerSaving.limit (h : PowerSaving j S c) :
    Tendsto (fun t ↦ S t / t^j) atTop (𝓝 c) := by
  obtain ⟨κ, C, hk, -, h⟩ := h
  have ht : Tendsto (fun t : ℝ ↦ C * t^(-κ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hk).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with t h ht
  rw [Real.norm_eq_abs, div_sub' (pow_ne_zero j ht.ne'),
    mul_comm (t^j) c, abs_div,
    abs_of_pos (pow_pos ht j), div_le_iff₀ (pow_pos ht j)]
  refine h.trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_natCast]
  ring

theorem PowerSaving.nonneg (h : PowerSaving j S c)
    (hn : ∀ᶠ t in atTop, 0 ≤ S t) : 0 ≤ c := by
  apply ge_of_tendsto h.limit
  filter_upwards [hn, eventually_gt_atTop (0:ℝ)] with t ht hp
  exact div_nonneg ht (pow_nonneg hp.le _)

theorem PowerSaving.unique (h : PowerSaving j S c) (g : PowerSaving j S d) : c = d :=
  tendsto_nhds_unique h.limit g.limit

theorem PowerSaving.split (h : PowerSaving j S c)
    (g : PowerSaving j R d) {d' : ℝ} (g' : PowerSaving j U d')
    (he : ∀ᶠ t in atTop, S t = R t + U t) : c = d + d' := by
  refine tendsto_nhds_unique h.limit ((g.limit.add g'.limit).congr' ?_)
  filter_upwards [he] with t ht
  rw [ht, add_div]

theorem PowerSaving.scale (h : PowerSaving j S c) {e : ℝ} (he : 0 < e) :
    PowerSaving j (fun t ↦ e * S t) (e*c) := by
  obtain ⟨κ, C, hk, hC, h⟩ := h
  refine ⟨κ, e*C, hk, mul_pos he hC, ?_⟩
  filter_upwards [h] with t ht
  rw [mul_assoc e c, ← mul_sub, abs_mul, abs_of_pos he, mul_assoc e C]
  exact mul_le_mul_of_nonneg_left ht he.le

end BeyondBox.GranvilleCount
