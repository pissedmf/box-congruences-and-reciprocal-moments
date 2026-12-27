module

public import BeyondBox.TwistAsymptotic.Scale
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Directional transfer, closed endpoint and the extra logarithm
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

theorem power_log_negligible {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) (m ℓ : ℕ) :
    Tendsto (fun X : ℝ => C * X ^ β * Real.log X ^ m / mainScale ℓ X) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((m : ℝ) - ℓ)
    (show 0 < 1 / 2 - β by linarith)).tendsto_div_nhds_zero).const_mul C
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  have hx : 0 < X := by linarith
  have hl := Real.log_pos hX
  rw [Real.rpow_sub hl, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_sub hx,
    mainScale, Real.sqrt_eq_rpow]
  field_simp

theorem direction_transfer {A N E : ℝ → ℝ} {ℓ : ℕ} {w c : ℝ} (hw : 0 < w)
    (hA : Tendsto (fun X => A X / mainScale ℓ X) atTop (𝓝 (w * c)))
    (hE : Tendsto (fun X => E X / mainScale ℓ X) atTop (𝓝 0))
    (h : ∀ᶠ X in atTop, w * N X ≤ A X ∧ A X ≤ w * N X + E X) :
    Tendsto (fun X => N X / mainScale ℓ X) atTop (𝓝 c) := by
  have hu := hA.div_const w
  have hl := (hA.sub hE).div_const w
  rw [mul_div_cancel_left₀ _ hw.ne'] at hu
  rw [sub_zero, mul_div_cancel_left₀ _ hw.ne'] at hl
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [h, eventually_mainScale_pos ℓ] with X hh hX
    rw [← sub_div, div_le_iff₀ hw, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hX]
    linarith [hh.2]
  · filter_upwards [h, eventually_mainScale_pos ℓ] with X hh hX
    rw [le_div_iff₀ hw, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hX]
    linarith [hh.1]

/-- The limiting lower bound at the endpoint uses one fixed smaller threshold
at a time. No uniformity in that threshold is required. -/
theorem endpoint_transfer {N : ℝ → ℝ → ℝ} {A : ℝ → ℝ} {ℓ j : ℕ} {α w K : ℝ}
    (hα : 0 < α) (hw : 0 < w)
    (hA : Tendsto (fun X => A X / mainScale ℓ X) atTop
      (𝓝 (w * K * poly ℓ j (4 * α))))
    (hu : ∀ᶠ X in atTop, w * N α X ≤ A X)
    (hmono : ∀ t, 0 < t → t < α → ∀ᶠ X in atTop, N t X ≤ N α X)
    (hl : ∀ t, 0 < t → t < α →
      Tendsto (fun X => N t X / mainScale ℓ X) atTop (𝓝 (K * poly ℓ j (4 * t)))) :
    Tendsto (fun X => N α X / mainScale ℓ X) atTop (𝓝 (K * poly ℓ j (4 * α))) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hc : Continuous (fun t : ℝ => K * poly ℓ j (4 * t)) :=
      continuous_const.mul ((continuous_poly ℓ j).comp (continuous_const.mul continuous_id))
    obtain ⟨δ, hδ, he⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hc) α hb
    obtain ⟨t, ht, hta⟩ := exists_between (max_lt hα (show α - δ < α by linarith))
    obtain ⟨ht0, htd⟩ := max_lt_iff.mp ht
    have htb : b < K * poly ℓ j (4 * t) :=
      he (show t ∈ Metric.ball α δ by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    filter_upwards [(tendsto_order.mp (hl t ht0 hta)).1 b htb, hmono t ht0 hta,
      eventually_mainScale_pos ℓ] with X hx hm hp
    exact lt_of_lt_of_le hx (div_le_div_of_nonneg_right hm hp.le)
  · intro b hb
    have h := hA.div_const w
    rw [mul_assoc, mul_div_cancel_left₀ _ hw.ne'] at h
    filter_upwards [(tendsto_order.mp h).2 b hb, hu, eventually_mainScale_pos ℓ] with X hx hm hp
    refine lt_of_le_of_lt ?_ hx
    rw [le_div_iff₀ hw, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
    linarith

theorem extra_log_diverges {N : ℝ → ℝ} {n : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ X in atTop, c * mainScale (n + 1) X ≤ N X) :
    Tendsto (fun X => N X / mainScale n X) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h, eventually_mainScale_pos n,
    Real.tendsto_log_atTop.eventually_ge_atTop (b / c)] with X hx hp hl
  rw [mainScale_succ] at hx
  have hh := (div_le_iff₀ hc).mp hl
  rw [le_div_iff₀ hp]
  calc
    _ ≤ Real.log X * c * mainScale n X := mul_le_mul_of_nonneg_right hh hp.le
    _ = c * (mainScale n X * Real.log X) := by ring
    _ ≤ _ := hx

/-- Every fixed positive threshold inherits a positive lower bound from
an interior asymptotic. -/
theorem all_positive_lower {N : ℝ → ℝ → ℝ} {n j : ℕ} {K α : ℝ}
    (hK : 0 < K) (hα : 0 < α)
    (hmono : ∀ t, 0 < t → t ≤ α → ∀ᶠ X in atTop, N t X ≤ N α X)
    (h : ∀ t : ℝ, 0 < t → t < 1 / 88 →
      Tendsto (fun X => N t X / mainScale (n + 1) X) atTop
        (𝓝 (K * poly (n + 1) j (4 * t)))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X in atTop, c * mainScale (n + 1) X ≤ N α X := by
  let t := min α (1 / 100)
  have ht : 0 < t := lt_min hα (by norm_num)
  have ht' : t ≤ 1 / 100 := min_le_right _ _
  have hp := mul_pos hK (poly_small_pos (Nat.succ_pos n) j
    (show 0 < 4 * t by positivity) (by linarith))
  refine ⟨_, half_pos hp, ?_⟩
  filter_upwards [(tendsto_order.mp (h t ht (by linarith))).1 _ (half_lt_self hp),
    hmono t ht (min_le_left _ _), eventually_mainScale_pos (n + 1)] with X hx hm hX
  exact ((lt_div_iff₀ hX).mp hx).le.trans hm

end BeyondBox.TwistAsymptotic
