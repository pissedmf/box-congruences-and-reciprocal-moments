module

public import BeyondBox.PowerProbability.Cells
public import BeyondBox.Dimension.Covers

/-!
# Hausdorff dimension at every positive threshold
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric Filter Real BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

open scoped ENNReal NNReal Topology

def threshold (S : Set ℕ) (c : ℝ) :=
  {x : ℝ | c ≤ limsup (fun Q => Worst S Q x) atTop}

private theorem cost_identity {u : ℝ} (hu : 0 < u) (C a w D : ℝ) (l : ℕ) :
    2 / (u / 2^l) * (C / u * exp (-a * w * log (2^l))) * (1 / (2:ℝ)^l)^D =
      (2*C/(u*u)) * exp ((1 - a*w - D) * log 2)^l := by
  have hY : 0 < (2 : ℝ)^l := by positivity
  calc
    _ = 2*C/(u*u) * (exp (log (2^l)) * exp (-a * w * log (2^l)) *
        (1 / (2:ℝ)^l)^D) := by
      rw [exp_log hY]
      field_simp
    _ = _ := by
      rw [Real.rpow_def_of_pos (by positivity : 0 < 1 / (2 : ℝ)^l),
        log_div one_ne_zero hY.ne', log_one, ← exp_add, ← exp_add, ← exp_natCast_mul, log_pow]
      congr 2
      ring

private theorem local_null {S : Set ℕ} {r : ℕ} {c u a w C D : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hu : 0 < u) (hu' : u ≤ 1) (hcu : u = c / (16 * r))
    (hC : 0 < C) (hD : 0 < D) (hD' : 1 - a * w < D)
    (h : ∀ Y : ℝ, 1 ≤ Y →
      volume.real (bad S r Y (2 * u)) ≤ C / u * exp (-a * w * log Y))
    (j : ℤ) :
    μH[D] (threshold S c ∩ Set.Ico (j : ℝ) (j+1)) = 0 := by
  have hy (l : ℕ) : 1 ≤ (2 : ℝ)^l := one_le_pow₀ (by norm_num)
  have hq (l : ℕ) : ∃ q : ℕ, 0 < q ∧ 1 / (q : ℝ) ≤ u / 2^l ∧
      (q : ℝ) ≤ 2 / (u / 2^l) := by
    exact net_size (by positivity) ((div_le_self hu.le (hy l)).trans hu')
  choose q hq₀ hq₁ hq₂ using hq
  let I := fun l => samples S r (2^l) u (q l)
  let R := fun l : ℕ => 1 / (2 : ℝ)^l
  let B := exp ((1 - a*w - D) * log 2)
  have hB : B < 1 := exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (log_pos (by norm_num)))
  have hs := (summable_geometric_of_lt_one (by unfold B; positivity) hB).mul_left (2*C/(u*u))
  have ht : Tendsto R atTop (𝓝 0) := by
    simpa only [R, one_div, Pi.inv_def] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  refine BeyondBox.Pairs.Correlation.Cantor.cover_null I (fun l => cell j (q l))
    hD ht hs (fun _ => by unfold B; positivity) (Eventually.of_forall ?_) ?_
  · intro l
    have hY : 0 < (2:ℝ)^l := by positivity
    refine ⟨by unfold R; positivity, fun k _ => ?_, ?_⟩
    · rw [cell, Real.ediam_Icc, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal ((hq₁ l).trans
        (div_le_div_of_nonneg_right hu' hY.le))
    · have hcard : ((I l).card : ℝ) ≤
          2 / (u / 2^l) * (C / u * exp (-a * w * log (2^l))) :=
        (sample_bound (hq₀ l) hY (hq₁ l)).trans
          (mul_le_mul (hq₂ l) (h _ (hy l)) measureReal_nonneg (by positivity))
      exact (mul_le_mul_of_nonneg_right hcard (by unfold R; positivity)).trans_eq
        (cost_identity hu C a w D l)
  · rintro x ⟨hx, hx'⟩
    have hm := frequent_miss hc hr hx
    rw [← hcu] at hm
    exact hm.mono fun l hl => sample_cover (hq₀ l) (by positivity) (hq₁ l) hx' hl

private theorem global_drop {S : Set ℕ} {r : ℕ} {c u a w C D : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hu : 0 < u) (hu' : u ≤ 1) (hcu : u = c / (16 * r))
    (hC : 0 < C) (hD : 0 < D) (hD' : 1 - a * w < D)
    (h : ∀ Y : ℝ, 1 ≤ Y →
      volume.real (bad S r Y (2 * u)) ≤ C / u * exp (-a * w * log Y)) :
    dimH (threshold S c) ≤ ENNReal.ofReal D := by
  have hm : μH[D] (threshold S c) = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null
      (local_null hc hr hu hu' hcu hC hD hD' h))
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩
  refine dimH_le_of_hausdorffMeasure_ne_top (d := Real.toNNReal D) ?_
  rw [Real.coe_toNNReal D hD.le, hm]
  exact ENNReal.zero_ne_top

/-- A fixed loss in the Hausdorff dimension for each positive threshold.
The constant is independent of that threshold. -/
theorem dimension_drop {s : Finset ℕ} {r : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hs' : s.Nonempty) (hr : Nat.Prime r) (hr' : r ∉ s) :
    ∃ b : ℝ, 0 < b ∧ ∀ c : ℝ, 0 < c → c ≤ 1 →
      dimH (threshold (insert r s : Finset ℕ) c) ≤
        ENNReal.ofReal (1 - b * c ^ (s.card : ℝ)⁻¹) := by
  obtain ⟨a, C, ha, hC, h⟩ := bad_estimate hs hs' hr hr'
  let β := min (1/2) (a/2)
  have hβ : 0 < β := by unfold β; positivity
  have hβa : β < a := (min_le_right _ _).trans_lt (by linarith)
  have hβ' : β ≤ 1/2 := min_le_left _ _
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr.pos
  have hr₀ := zero_lt_one.trans_le hr'
  let e := (s.card : ℝ)⁻¹
  refine ⟨β / (16 * r : ℝ)^e, by positivity, fun c hc hc' => ?_⟩
  let u := c / (16 * r)
  let w := u ^ e
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one (by positivity : 0 < 16 * (r:ℝ))).mpr (by linarith)
  have hw : 0 < w := Real.rpow_pos_of_pos hu _
  have hw' : w ≤ 1 := Real.rpow_le_one hu.le hu' (by unfold e; positivity)
  have he : w ^ s.card = u := Real.rpow_inv_natCast_pow hu.le (card_pos.mpr hs').ne'
  have hD : 0 < 1 - β*w := by nlinarith
  have hD' : 1 - a*w < 1 - β*w := by nlinarith
  have hb : β / (16 * r : ℝ)^e * c ^ e = β*w := by
    unfold w u
    rw [Real.div_rpow hc.le (by positivity)]
    ring
  rw [hb]
  refine global_drop hc hr.pos hu hu' rfl hC hD hD' fun Y hY => ?_
  have ht := h Y w hY hw hw'
  rw [he] at ht
  exact ht

end BeyondBox.PowerProbability
