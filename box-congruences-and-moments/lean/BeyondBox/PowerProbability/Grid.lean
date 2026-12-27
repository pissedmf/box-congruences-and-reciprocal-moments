module

public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Rational grids on the circle
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric
open scoped Classical

namespace BeyondBox.PowerProbability


theorem real_univ : volume.real (Set.univ : Set UnitAddCircle) = 1 := by
  simp [Measure.real]

theorem real_ball (x : UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (ball x u) = min 1 (2 * u) := by
  rw [← measureReal_congr AddCircle.closedBall_ae_eq_ball, Measure.real,
    AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]

theorem real_ball_le (x : UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (ball x u) ≤ 2 * u := by
  rw [real_ball x hu]
  exact min_le_right _ _

theorem circle_le_abs (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  by_cases hx : |x| ≤ |(1 : ℝ)| / 2
  · exact ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr hx).le
  · exact (AddCircle.norm_le_half_period _ one_ne_zero).trans (le_of_not_ge hx)

theorem dist_nsmul (n : ℕ) (x y : UnitAddCircle) :
    dist (n • x) (n • y) ≤ (n : ℝ) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm x y, ← smul_sub]
  exact norm_nsmul_le

theorem mp_nsmul {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (fun y : UnitAddCircle => n • y) := by
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
  · subst n
    simp only [one_smul]
    exact MeasurePreserving.id _
  · exact (AddCircle.ergodic_nsmul h).toMeasurePreserving

/-- The grid index is restricted to `range q` when used in a sum. -/
def grid (q k : ℕ) : UnitAddCircle := ↑((k : ℝ) / q)

theorem grid_annul {q : ℕ} (hq : 0 < q) (k : ℕ) : q • grid q k = 0 := by
  rw [grid, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨(k : ℤ), by simp⟩

theorem grid_net {q : ℕ} (hq : 0 < q) (x : UnitAddCircle) :
    ∃ k ∈ range q, dist x (grid q k) < 1 / q := by
  obtain ⟨y, hy, rfl⟩ := AddCircle.eq_coe_Ico x
  have hy' : 0 ≤ y * q := mul_nonneg hy.1 (by positivity)
  have hq' : (0 : ℝ) < q := by positivity
  refine ⟨⌊y * q⌋₊, mem_range.mpr ((Nat.floor_lt hy').mpr ?_), ?_⟩
  · simpa only [one_mul] using mul_lt_mul_of_pos_right hy.2 hq'
  · rw [grid, dist_eq_norm, ← AddCircle.coe_sub]
    refine lt_of_le_of_lt (circle_le_abs _) ?_
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hq').mpr (Nat.floor_le hy'))),
      lt_div_iff₀ hq', sub_mul, div_mul_cancel₀ _ hq'.ne']
    linarith [Nat.lt_floor_add_one (y * q)]

private theorem grid_ne {q i j : ℕ} (hi : i < q) (hj : j < q) (hij : i ≠ j) :
    grid q i ≠ grid q j := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hf : ∀ k < q, (k : ℝ) / q ∈ Set.Ico 0 (0 + 1 : ℝ) := by
    intro k hk
    exact ⟨by positivity, (div_lt_iff₀ hq).mpr (by simpa using (Nat.cast_lt (α := ℝ)).mpr hk)⟩
  intro e
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hf i hi) (hf j hj)).mp e
  exact hij (Nat.cast_injective (div_left_inj₀ hq.ne' |>.mp he))

theorem grid_spacing {q i j : ℕ} (hi : i < q) (hj : j < q) (hij : i ≠ j) :
    1 / (q : ℝ) ≤ dist (grid q i) (grid q j) := by
  have hq := Nat.zero_lt_of_lt hi
  have he : q • (grid q i - grid q j) = 0 := by
    rw [smul_sub, grid_annul hq, grid_annul hq, sub_self]
  have hf := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q, hq, he⟩
  rw [dist_eq_norm, div_le_iff₀' (by positivity : (0 : ℝ) < q), ← nsmul_eq_mul]
  exact (AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf
    (sub_ne_zero.mpr (grid_ne hi hj hij))).trans
      (nsmul_le_nsmul_left (norm_nonneg _) (Nat.le_of_dvd hq (addOrderOf_dvd_of_nsmul_eq_zero he)))

/-- Lift the grid shift through a multiplier coprime to the mesh denominator. -/
theorem lift_grid {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) (k : ℕ) :
    ∃ u : UnitAddCircle, q • u = 0 ∧ a • u = grid q k := by
  have h := Nat.gcd_eq_gcd_ab a q
  rw [ha.gcd_eq_one, Nat.cast_one] at h
  refine ⟨a.gcdA q • grid q k, ?_, ?_⟩
  · rw [smul_comm, grid_annul hq, smul_zero]
  · have he := congrArg (fun n : ℤ => n • grid q k) h
    rw [one_smul, add_smul, mul_zsmul, mul_zsmul, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul, smul_comm q, grid_annul hq, smul_zero, add_zero] at he
    exact he.symm


/-- Count the grid points lying in a set, after an arbitrary translation. -/
def gridCount (q : ℕ) (A : Set UnitAddCircle) (z : UnitAddCircle) : ℝ :=
  ↑((range q).filter fun k => z + grid q k ∈ A).card

theorem gridCount_ball {q : ℕ} (hq : 0 < q) (z γ : UnitAddCircle)
    {u : ℝ} (hu : 0 ≤ u) :
    gridCount q (ball γ u) z ≤ (q : ℝ) * (2 * u + 1 / q) := by
  let s := (range q).filter fun k => z + grid q k ∈ ball γ u
  let t := (1 / (q : ℝ)) / 2
  let B := fun k => ball (z + grid q k) t
  have ht : 0 < t := by unfold t; positivity
  have hd : (s : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    apply ball_disjoint_ball
    rw [dist_add_left, show t + t = 1 / q by unfold t; ring]
    exact grid_spacing (mem_range.mp (mem_filter.mp hi).1)
      (mem_range.mp (mem_filter.mp hj).1) hij
  have hv : ∀ i, volume.real (B i) = 1 / q := by
    intro i
    have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    unfold B
    rw [real_ball _ ht.le, show 2 * t = 1 / q by unfold t; ring,
      min_eq_right (one_div_le_one_div_of_le zero_lt_one hq' |>.trans (le_of_eq (div_one _)))]
  have hs : (⋃ i ∈ s, B i) ⊆ ball γ (u + t) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hx
    have hi' := mem_ball.mp (mem_filter.mp hi).2
    exact mem_ball.mpr ((dist_triangle x (z + grid q i) γ).trans_lt
      ((add_lt_add (mem_ball.mp hix) hi').trans_eq (add_comm _ _)))
  have h := (measureReal_mono hs (μ := volume)).trans (real_ball_le _ (add_nonneg hu ht.le))
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)] at h
  simp only [hv, sum_const, nsmul_eq_mul, mul_one_div] at h
  rw [mul_comm (q : ℝ), ← div_le_iff₀ (by positivity : (0 : ℝ) < q)]
  exact h.trans_eq (by unfold t; ring)

/-- If a set contains every mesh point within one mesh of `B`, its grid
count is bounded below even for the least favourable translate. -/
theorem gridCount_cover {q : ℕ} (hq : 0 < q) (z : UnitAddCircle)
    {A B : Set UnitAddCircle}
    (hs : ∀ x ∈ B, ∀ y, dist x y < 1 / q → y ∈ A) :
    (q : ℝ) * (volume.real B / 2) ≤ gridCount q A z := by
  let s := (range q).filter fun k => z + grid q k ∈ A
  have he : B ⊆ ⋃ k ∈ s, ball (z + grid q k) (1 / q) := by
    intro x hx
    obtain ⟨k, hk, h⟩ := grid_net hq (x - z)
    have hd : dist x (z + grid q k) < 1 / q := by
      rw [← sub_add_cancel x z, add_comm z, dist_add_right]
      exact h
    exact Set.mem_iUnion₂.mpr ⟨k, mem_filter.mpr ⟨hk, hs x hx _ hd⟩, mem_ball.mpr hd⟩
  have h := (measureReal_mono he (μ := volume) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      (sum_le_sum fun k _ => real_ball_le _ (by positivity)))
  simp only [sum_const, nsmul_eq_mul] at h
  change _ ≤ (s.card : ℝ)
  have hq' : (0 : ℝ) < q := by positivity
  field_simp at h ⊢
  linarith

end BeyondBox.PowerProbability
