module

public import BeyondBox.GranvilleCount.Chart
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Dyadic strip covers for one homogeneous chart
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ENNReal

def strip (t R d : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1| ≤ 2*R ∧ |z.2 - t*z.1| ≤ d}

theorem measurable_strip (t R d : ℝ) : MeasurableSet (strip t R d) := by
  exact (isClosed_le (show Continuous (fun z : ℝ × ℝ ↦ |z.1|) by fun_prop)
    (continuous_const (y := 2*R))).measurableSet.inter
      (isClosed_le (show Continuous (fun z : ℝ × ℝ ↦ |z.2-t*z.1|) by fun_prop)
        (continuous_const (y := d))).measurableSet

theorem strip_volume (t : ℝ) {R d : ℝ} (hd : 0 ≤ d) :
    volume (strip t R d) = ENNReal.ofReal (8 * R * d) := by
  have he : (fun x : ℝ ↦ volume (Prod.mk x ⁻¹' strip t R d)) =
      (Icc (-(2*R)) (2*R)).indicator (fun _ ↦ ENNReal.ofReal (2*d)) := by
    funext x
    by_cases hx : |x| ≤ 2*R
    · have hh : Prod.mk x ⁻¹' strip t R d = Icc (t*x-d) (t*x+d) := by
        ext y
        change (|x| ≤ 2*R ∧ |y-t*x| ≤ d) ↔ _
        rw [and_iff_right hx, abs_le, mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      rw [hh, Real.volume_Icc, indicator_of_mem (abs_le.mp hx)]
      congr 1
      ring
    · have hh : Prod.mk x ⁻¹' strip t R d = ∅ := by ext y; simp [strip, hx]
      rw [hh, measure_empty, indicator_of_notMem (mt abs_le.mpr hx)]
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurable_strip _ _ _), he,
    lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul
      (by positivity : (0:ℝ) ≤ 2*d)]
  congr 1
  ring

def cover (s : Finset ℝ) (C B : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  ⋃ k : ℕ, ⋃ t ∈ s, strip t (2^k * B) (C/(2^k * B)^(n+1))

theorem measurable_cover (s : Finset ℝ) (C B : ℝ) (n : ℕ) : MeasurableSet (cover s C B n) :=
  MeasurableSet.iUnion (fun _ ↦ s.measurableSet_biUnion (fun _ _ ↦ measurable_strip _ _ _))

theorem cover_volume (s : Finset ℝ) {C B : ℝ} (hc : 0 < C) (hb : 0 < B)
    {n : ℕ} (hn : 0 < n) :
    volume (cover s C B n) ≤ ENNReal.ofReal ((s.card:ℝ) * 16 * C / B^n) := by
  let u := (s.card:ℝ) * 8 * C / B^n
  have hu : 0 ≤ u := by unfold u; positivity
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he : (s.card:ℝ) * 16 * C / B^n = ∑' k : ℕ, u * (1/2:ℝ)^k := by
    rw [hg.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    unfold u
    ring
  rw [he, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hg.mul_left u)]
  refine (measure_iUnion_le _).trans (tsum_le_tsum (fun k ↦ ?_))
  refine (measure_biUnion_finset_le s _).trans ?_
  let R := (2:ℝ)^k * B
  have hr : 0 < R := by unfold R; positivity
  have h₂ : (2:ℝ)^k * B^n ≤ R^n := by
    rw [show R = 2^k*B from rfl, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by norm_num)) hn.ne')
      (by positivity)
  have hmono : 8 * R * (C / R^(n+1)) ≤ 8 * C / (2^k * B^n) := by
    rw [show 8 * R * (C / R^(n+1)) = 8 * C / R^n by rw [pow_succ]; field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h₂
  change (∑ t ∈ s, volume (strip t R (C/R^(n+1)))) ≤ _
  simp only [strip_volume _ (by positivity : 0 ≤ C / R^(n+1))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.sum_const,
    nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hmono
    (Nat.cast_nonneg s.card)).trans_eq ?_)
  unfold u
  rw [div_pow, one_pow]
  ring

/-- Chart coordinates send each tail annulus into finitely many thin strips. -/
theorem RegularChart.tail_cover {g : ℝ → ℝ} (hg : RegularChart g) (n : ℕ) :
    ∃ s : Finset ℝ, ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 < B → ∀ x y : ℝ,
      B ≤ |x| → |y| ≤ |x| → |x^(n+2) * g (y/x)| ≤ 1 → (x,y) ∈ GranvilleCount.cover s C B n := by
  obtain ⟨s, C, hc, h⟩ := hg.strips (n+1)
  refine ⟨s, C, hc, fun B hb x y hx hy hxy ↦ ?_⟩
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hb).mpr hx)
    (by norm_num : (1:ℝ) < 2)
  obtain ⟨t, ht, he⟩ := h (2^k * B) (by positivity) x y ((le_div_iff₀ hb).mp hk) hy hxy
  refine mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, ?_, he⟩⟩⟩
  change |x| ≤ 2 * (2 ^ k * B)
  rw [← mul_assoc, ← pow_succ', ← div_le_iff₀ hb]
  exact hk'.le

end BeyondBox.GranvilleCount
