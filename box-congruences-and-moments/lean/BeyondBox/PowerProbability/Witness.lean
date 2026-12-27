module

public import BeyondBox.PowerProbability.MissBound

/-!
# A common net of targets on each dyadic interval
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

theorem net_size {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ q : ℕ, 0 < q ∧ 1 / (q : ℝ) ≤ u ∧ (q : ℝ) ≤ 2 / u := by
  let q := ⌈u⁻¹⌉₊
  have hq : 0 < q := Nat.ceil_pos.mpr (by positivity)
  refine ⟨q, hq, (div_le_iff₀' (by positivity : (0:ℝ) < q)).mpr ?_, ?_⟩
  · rw [← div_le_iff₀ hu, one_div]
    exact Nat.le_ceil _
  · rw [le_div_iff₀ hu]
    have h := mul_lt_mul_of_pos_right
      (show (q : ℝ) < u⁻¹ + 1 from Nat.ceil_lt_add_one (by positivity)) hu
    rw [add_mul, inv_mul_cancel₀ hu.ne', one_mul] at h
    linarith

variable {S : Set ℕ} {r : ℕ} {Q Y u : ℝ} {x γ : UnitAddCircle}

/-- A target is missed at a given scale. The exceptional event ranges over
all shifts, including shifts that depend on the coefficient. -/
def bad (S : Set ℕ) (r : ℕ) (Y u : ℝ) :=
  {x : UnitAddCircle | ∃ γ, x ∈ miss S r Y γ u}

theorem near_hit (h : x ∉ bad S r Y u) (γ : UnitAddCircle) :
    ∃ n, available S r Y n ∧ dist (n • x) γ < u := by
  by_contra! hh
  exact h ⟨γ, hh⟩

theorem bad_near {v : ℝ} {y : UnitAddCircle} (hY : 0 < Y)
    (h : x ∈ bad S r Y (u + v)) (hd : dist x y ≤ v / Y) :
    y ∈ bad S r Y u := by
  obtain ⟨γ, h⟩ := h
  refine ⟨γ, fun n hn => ?_⟩
  have hb : dist (n • x) (n • y) ≤ v := by
    refine (dist_nsmul n x y).trans ?_
    exact (mul_le_mul_of_nonneg_right hn.2.2.1 dist_nonneg).trans ((le_div_iff₀' hY).mp hd)
  linarith [h n hn, dist_triangle (n • x) (n • y) γ]

theorem bad_cover {q : ℕ} (hq : 0 < q) (hqu : 1 / (q : ℝ) ≤ u) :
    bad S r Y (2 * u) ⊆ ⋃ k ∈ range q, miss S r Y (grid q k) u := by
  rintro x ⟨γ, hx⟩
  obtain ⟨k, hk, hd⟩ := grid_net hq γ
  refine Set.mem_iUnion₂.mpr ⟨k, hk, fun n hn => ?_⟩
  rw [dist_comm] at hd
  linarith [hx n hn, dist_triangle (n • x) (grid q k) γ]

/-- Union bound for a missed shift, including the loss from a net of
at most twice the reciprocal radius. -/
theorem bad_estimate {s : Finset ℕ} {r : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hs' : s.Nonempty) (hr : Nat.Prime r) (hr' : r ∉ s) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ (Y w : ℝ), 1 ≤ Y → 0 < w → w ≤ 1 →
      volume.real (bad (insert r s : Finset ℕ) r Y (2 * w^s.card)) ≤
        C / w^s.card * Real.exp (-a * w * Real.log Y) := by
  obtain ⟨a, C, ha, hC, h⟩ := miss_bound hs hs' hr hr'
  refine ⟨a, 2 * C, ha, by positivity, fun Y w hY hw hw' => ?_⟩
  obtain ⟨q, hq, hq₁, hq₂⟩ := net_size (pow_pos hw s.card) (pow_le_one₀ hw.le hw')
  refine (measureReal_mono (bad_cover hq hq₁) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (sum_le_sum fun k _ => h Y w hY hw hw' (grid q k)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hq₂ (by positivity)).trans_eq ?_
  ring

end BeyondBox.PowerProbability
