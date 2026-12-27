module

public import BeyondBox.MovingObstruction.Arithmetic

/-!
# Infinitely many sample sizes with a common near-integer grid
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Classical

namespace BeyondBox.MovingObstruction

open scoped Topology

variable {α C t c L : ℝ} {q : ℕ} {a w : ℤ}

/-- At this scale every admissible frequency is close to a grid point. -/
def Grid (α C t s : ℝ) (N : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ 1 / 16 ≤ (q : ℝ) * (s * (N : ℝ) ^ (-t)) ∧
    (q : ℝ) * (s * (N : ℝ) ^ (-t)) ≤ 1 / 8 ∧
    ∀ w : ℤ, |(w : ℝ)| ≤ C * (N : ℝ) ^ 2 →
      ∃ z : ℤ, |(q : ℝ) * (α * w) - z| ≤ 1 / 100

def sizeAt (c t : ℝ) (q : ℕ) := ⌊c * (q : ℝ) ^ t⁻¹⌋₊

theorem sizeAt_tendsto (hc : 0 < c) (ht : 0 < t) : Tendsto (sizeAt c t) atTop atTop :=
  tendsto_nat_floor_atTop.comp (((tendsto_rpow_atTop (inv_pos.mpr ht)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc)

theorem grid_scale (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun q : ℕ => (q : ℝ) * ((c ^ t / 12) * (sizeAt c t q : ℝ) ^ (-t)))
      atTop (𝓝 (1 / 12)) := by
  have h := (tendsto_nat_floor_mul_div_atTop hc.le).comp
    ((tendsto_rpow_atTop (inv_pos.mpr ht)).comp tendsto_natCast_atTop_atTop)
  have he : 0 < c ^ t := by positivity
  have hf := (h.rpow_const (p := t) (Or.inl hc.ne')).inv₀ he.ne'
  convert hf.const_mul (c ^ t / 12) using 1
  · ext q
    simp only [Function.comp_apply, sizeAt]
    rw [div_rpow (by positivity) (by positivity),
      rpow_inv_rpow (by positivity) ht.ne', rpow_neg (by positivity), inv_div]
    ring
  · field_simp

theorem grid_error (hc : 0 < c) (hC : 0 < C) (hsmall : C * L * c ^ 2 ≤ 1 / 100)
    (ha : (q : ℝ) ^ (2 / t) * |(q : ℝ) * α - a| ≤ L)
    (hw : |(w : ℝ)| ≤ C * (sizeAt c t q : ℝ) ^ 2) :
    |(q : ℝ) * (α * w) - ((a * w : ℤ) : ℝ)| ≤ 1 / 100 := by
  have hn : (sizeAt c t q : ℝ) ≤ c * (q : ℝ) ^ t⁻¹ := Nat.floor_le (by positivity)
  have hn' : (sizeAt c t q : ℝ) ^ 2 ≤ c ^ 2 * (q : ℝ) ^ (2 / t) := by
    have hm := pow_le_pow_left₀ (show (0 : ℝ) ≤ sizeAt c t q by positivity) hn 2
    rw [mul_pow, ← rpow_mul_natCast (by positivity)] at hm
    norm_num at hm
    rwa [show t⁻¹ * 2 = 2 / t by ring] at hm
  rw [Int.cast_mul, ← mul_assoc, ← sub_mul, abs_mul]
  calc
    _ ≤ |(q : ℝ) * α - a| * (C * (c ^ 2 * (q : ℝ) ^ (2 / t))) :=
      mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hn' hC.le)) (abs_nonneg _)
    _ = C * ((q : ℝ) ^ (2 / t) * |(q : ℝ) * α - a|) * c ^ 2 := by ring
    _ ≤ C * L * c ^ 2 := by gcongr
    _ ≤ 1 / 100 := hsmall

/-- The same subsequence works for all finite clouds and all centers. -/
theorem grids_recur (hC : 0 < C) (ht : 0 < t) (h : Recurrent α t) :
    ∃ s : ℝ, 0 < s ∧ ∃ᶠ N in atTop, Grid α C t s N := by
  obtain ⟨L, _, hf⟩ := h
  obtain ⟨u, hu, he⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 100) (C * L)
  let c := √u
  have hc : 0 < c := sqrt_pos.mpr hu
  have hsmall : C * L * c ^ 2 ≤ 1 / 100 := by
    rw [show c ^ 2 = u from sq_sqrt hu.le]
    exact he.le
  have hr := grid_scale hc ht
  have hlo := hr.eventually (le_mem_nhds (by norm_num : (1 : ℝ) / 16 < 1 / 12))
  have hhi := hr.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) / 12 < 1 / 8))
  refine ⟨c ^ t / 12, by positivity, (sizeAt_tendsto hc ht).frequently ?_⟩
  refine (hf.and_eventually ((eventually_gt_atTop 0).and (hlo.and hhi))).mono ?_
  rintro q ⟨⟨a, ha⟩, hq, hl, hh⟩
  exact ⟨q, hq, hl, hh, fun w hw => ⟨a * w, grid_error hc hC hsmall ha hw⟩⟩

end BeyondBox.MovingObstruction
