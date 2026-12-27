module

public import BeyondBox.PowerProbability.Metric

/-!
# Disjoint neighborhoods of exceptional cells
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric Filter BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

def samples (S : Set ℕ) (r : ℕ) (Y u : ℝ) (q : ℕ) :=
  (range q).filter fun k => grid q k ∈ bad S r Y (3 * u)

def cell (j : ℤ) (q k : ℕ) : Set ℝ :=
  Set.Icc ((j : ℝ) + k / (q : ℝ)) ((j : ℝ) + k / (q : ℝ) + 1 / q)

variable {S : Set ℕ} {r q : ℕ} {Y u : ℝ}

theorem sample_bound (hq : 0 < q) (hY : 0 < Y) (hqu : 1 / (q : ℝ) ≤ u / Y) :
    ((samples S r Y u q).card : ℝ) ≤ q * volume.real (bad S r Y (2 * u)) := by
  let s := samples S r Y u q
  let t := (1 / (q : ℝ)) / 2
  let B := fun k => ball (grid q k) t
  have ht : 0 < t := by unfold t; positivity
  have hd : (s : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [show t + t = 1 / q by unfold t; ring]
    exact grid_spacing (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) hij
  have hv : ∀ i, volume.real (B i) = 1 / q := by
    intro i
    have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    unfold B
    rw [real_ball _ ht.le, show 2 * t = 1 / q by unfold t; ring,
      min_eq_right (one_div_le_one_div_of_le zero_lt_one hq' |>.trans (le_of_eq (div_one _)))]
  have hs : (⋃ i ∈ s, B i) ⊆ bad S r Y (2 * u) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hx
    have hi' := (mem_filter.mp hi).2
    rw [show 3 * u = 2 * u + u by ring] at hi'
    refine bad_near hY hi' ?_
    rw [dist_comm]
    exact (mem_ball.mp hix).le.trans ((half_le_self (by positivity : 0 ≤ 1 / (q:ℝ))).trans hqu)
  have h := measureReal_mono hs (μ := volume) (measure_ne_top _ _)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)] at h
  simp only [hv, sum_const, nsmul_eq_mul, mul_one_div] at h
  exact (div_le_iff₀' (by positivity : 0 < (q : ℝ))).mp h

theorem sample_cover (hq : 0 < q) (hY : 0 < Y) (hqu : 1 / (q : ℝ) ≤ u / Y)
    {x : ℝ} {j : ℤ} (hx : x ∈ Set.Ico (j : ℝ) (j + 1))
    (hb : (x : UnitAddCircle) ∈ bad S r Y (4 * u)) :
    ∃ k ∈ samples S r Y u q, x ∈ cell j q k := by
  let k := ⌊(x - j) * q⌋₊
  have hq' : (0 : ℝ) < q := by positivity
  have hx₀ := sub_nonneg.mpr hx.1
  have hx₁ : x - j < 1 := by linarith [hx.2]
  have h₀ : 0 ≤ (x - j) * q := by positivity
  have hk : k < q := (Nat.floor_lt h₀).mpr
    (by simpa using mul_lt_mul_of_pos_right hx₁ hq')
  have ha : k / (q : ℝ) ≤ x - j := (div_le_iff₀ hq').mpr (Nat.floor_le h₀)
  have hz : x - j - k / (q : ℝ) < 1 / q := by
    rw [lt_div_iff₀ hq', sub_mul, div_mul_cancel₀ _ hq'.ne']
    exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  refine ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, ?_⟩, ⟨by linarith, by linarith⟩⟩
  rw [show 4 * u = 3 * u + u by ring] at hb
  refine bad_near hY hb ?_
  have hj : ((j : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨j, by simp⟩
  have hd := circle_le_abs (x - j - k / (q : ℝ))
  rw [AddCircle.coe_sub, AddCircle.coe_sub, hj, sub_zero, abs_of_nonneg (sub_nonneg.mpr ha)] at hd
  rw [grid, dist_eq_norm]
  exact hd.trans (hz.le.trans hqu)

theorem frequent_miss {c : ℝ} (hc : 0 < c) (hr : 0 < r) {x : ℝ}
    (hx : c ≤ limsup (fun Q => Worst S Q x) atTop) :
    ∃ᶠ l : ℕ in atTop, (x : UnitAddCircle) ∈ bad S r (2^l) (4 * (c / (16*r))) := by
  by_contra h
  have h' := not_frequently.mp h
  have he : ∀ᶠ Q in atTop, Worst S Q x ≤ c / 2 := by
    apply dyadic_transfer
    filter_upwards [h'] with l hl
    intro Q hQ hQ'
    have hY : 1 ≤ (2 : ℝ)^l := one_le_pow₀ (by norm_num)
    refine (worst_le_supported S (hY.trans hQ) x).trans
      ((from_window hl (by positivity) hY hQ hQ').trans_eq ?_)
    field_simp
    ring
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun Q => Worst S Q x) :=
    ⟨0, (eventually_ge_atTop 0).mono fun _ hQ => Worst_nonneg hQ⟩
  have := hx.trans (limsup_le_of_le hb.isCoboundedUnder_le he)
  linarith

end BeyondBox.PowerProbability
