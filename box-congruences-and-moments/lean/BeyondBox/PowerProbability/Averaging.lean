module

public import BeyondBox.PowerProbability.Grid

/-!
# Exact averaging on the fibres of multiplication
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric
open scoped Classical

namespace BeyondBox.PowerProbability

/-- Pullback by a positive integer multiplier. -/
def pull (n : ℕ) (A : Set UnitAddCircle) := (fun x : UnitAddCircle => n • x) ⁻¹' A

theorem pull_meas (n : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    MeasurableSet (pull n A) :=
  hA.preimage (continuous_nsmul n).measurable

theorem pull_vol {n : ℕ} (hn : 0 < n) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    volume.real (pull n A) = volume.real A :=
  (mp_nsmul hn).measureReal_preimage hA.nullMeasurableSet

theorem mem_pull {n : ℕ} {A : Set UnitAddCircle} {x : UnitAddCircle} :
    x ∈ pull n A ↔ n • x ∈ A := Iff.rfl

/-- Indicator sum for a finite family, used for grids and second moments. -/
def mult {ι : Type*} (s : Finset ι) (A : ι → Set UnitAddCircle) (x : UnitAddCircle) : ℝ :=
  ∑ i ∈ s, (A i).indicator (fun _ => (1 : ℝ)) x

theorem mult_int {ι : Type*} (s : Finset ι) {A : ι → Set UnitAddCircle}
    (hA : ∀ i, MeasurableSet (A i)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    Integrable (mult s A) μ :=
  integrable_finsetSum s fun i _ => (integrable_const _).indicator (hA i)

theorem mult_integral {ι : Type*} (s : Finset ι) {A : ι → Set UnitAddCircle}
    (hA : ∀ i, MeasurableSet (A i)) (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    (∫ x, mult s A x ∂μ) = ∑ i ∈ s, μ.real (A i) := by
  unfold mult
  rw [integral_finsetSum s (fun i _ => (integrable_const _).indicator (hA i))]
  exact sum_congr rfl fun i _ => integral_indicator_one (hA i)

/-- The sample average can be integrated against any event depending on `q • x`.
In particular later blocks of the sieve need no independence assumption. -/
theorem grid_integral {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {A E : Set UnitAddCircle} (hA : MeasurableSet A) (hE : MeasurableSet E) :
    Integrable (fun x => gridCount q A (a • x)) (volume.restrict (pull q E)) ∧
    (∫ x in pull q E, gridCount q A (a • x)) =
      (q : ℝ) * volume.real (pull a A ∩ pull q E) := by
  let B := fun k : ℕ => (fun x : UnitAddCircle => a • x + grid q k) ⁻¹' A
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    hA.preimage ((continuous_nsmul a).add continuous_const).measurable
  have he : (fun x => gridCount q A (a • x)) = mult (range q) B := by
    ext x
    simp only [mult, gridCount, natCast_card_filter, Set.indicator, B, Set.mem_preimage]
  rw [he, mult_integral _ hB]
  refine ⟨mult_int _ hB _, ?_⟩
  have hv (k : ℕ) :
      (volume.restrict (pull q E)).real (B k) = volume.real (pull a A ∩ pull q E) := by
    obtain ⟨u, hqu, hau⟩ := lift_grid hq ha k
    rw [measureReal_restrict_apply (hB k)]
    have hs : B k ∩ pull q E = (fun x => x + u) ⁻¹' (pull a A ∩ pull q E) := by
      ext x
      simp only [Set.mem_inter_iff, B, Set.mem_preimage, mem_pull, smul_add, hqu, hau, add_zero]
    rw [hs]
    exact (measurePreserving_add_right volume u).measureReal_preimage
      ((pull_meas _ hA).inter (pull_meas _ hE)).nullMeasurableSet
  simp only [hv, sum_const, card_range, nsmul_eq_mul]

theorem upper_grid {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {A E : Set UnitAddCircle} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {c : ℝ} (h : ∀ z, gridCount q A z ≤ (q : ℝ) * c) :
    volume.real (pull a A ∩ pull q E) ≤ c * volume.real E := by
  obtain ⟨hi, he⟩ := grid_integral hq ha hA hE
  have ht := integral_mono hi (integrable_const ((q : ℝ) * c)) (fun x => h (a • x))
  rw [he, setIntegral_const, pull_vol hq hE, smul_eq_mul,
    mul_comm (volume.real E), mul_assoc] at ht
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < q)).mp ht

theorem lower_grid {a q : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q)
    {A E : Set UnitAddCircle} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {c : ℝ} (h : ∀ z, (q : ℝ) * c ≤ gridCount q A z) :
    c * volume.real E ≤ volume.real (pull a A ∩ pull q E) := by
  obtain ⟨hi, he⟩ := grid_integral hq ha hA hE
  have ht := integral_mono (integrable_const ((q : ℝ) * c)) hi (fun x => h (a • x))
  rw [he, setIntegral_const, pull_vol hq hE, smul_eq_mul,
    mul_comm (volume.real E), mul_assoc] at ht
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < q)).mp ht

def hit (n : ℕ) (γ : UnitAddCircle) (u : ℝ) := pull n (ball γ u)

theorem hit_meas (n : ℕ) (γ : UnitAddCircle) (u : ℝ) : MeasurableSet (hit n γ u) :=
  pull_meas _ measurableSet_ball

theorem hit_vol {n : ℕ} (hn : 0 < n) (γ : UnitAddCircle) {u : ℝ} (hu : 0 ≤ u)
    (hu' : 2 * u ≤ 1) : volume.real (hit n γ u) = 2 * u := by
  rw [hit, pull_vol hn measurableSet_ball, real_ball _ hu, min_eq_right hu']

theorem hit_mul (m n : ℕ) (γ : UnitAddCircle) (u : ℝ) :
    hit (m * n) γ u = pull n (hit m γ u) := by
  ext x
  simp only [hit, mem_pull, mul_smul]

theorem pair_coprime {a b : ℕ} (hb : 0 < b) (hab : Nat.Coprime a b)
    (γ : UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (hit a γ u ∩ hit b γ u) ≤ (2 * u + 1 / b) * (2 * u) :=
  (upper_grid hb hab measurableSet_ball measurableSet_ball
    (fun z => gridCount_ball hb z γ hu)).trans
    (mul_le_mul_of_nonneg_left (real_ball_le _ hu) (by positivity))

theorem pair_reduced {a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hab : Nat.Coprime a b) (γ : UnitAddCircle) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (hit (a*d) γ u ∩ hit (b*d) γ u) ≤
      (2 * u + 1 / (max a b : ℕ)) * (2 * u) := by
  rw [hit_mul a, hit_mul b]
  have he : pull d (hit a γ u) ∩ pull d (hit b γ u) = pull d (hit a γ u ∩ hit b γ u) := rfl
  rw [he, pull_vol hd ((hit_meas _ _ _).inter (hit_meas _ _ _))]
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact pair_coprime hb hab γ hu
  · rw [max_eq_left h, Set.inter_comm]
    exact pair_coprime ha hab.symm γ hu


variable {ι : Type*} (s : Finset ι) (A : ι → Set UnitAddCircle)

theorem mult_square (x : UnitAddCircle) :
    mult s A x ^ 2 = mult (s ×ˢ s) (fun ij => A ij.1 ∩ A ij.2) x := by
  rw [sq, mult, mult, sum_product, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]

theorem mult_zero {x : UnitAddCircle} (hx : x ∉ ⋃ i ∈ s, A i) :
    mult s A x = 0 := by
  refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
  exact fun hx' => hx (Set.mem_iUnion₂.mpr ⟨i, hi, hx'⟩)

/-- A useful form of the second moment inequality with all integrability
obligations discharged for finite families. -/
theorem union_lower (hA : ∀ i, MeasurableSet (A i)) {c D : ℝ} (hc : 0 < c)
    (hD : 0 < D) (h1 : ∑ i ∈ s, volume.real (A i) = c)
    (h2 : ∑ i ∈ s, ∑ j ∈ s, volume.real (A i ∩ A j) ≤ c ^ 2 * D) :
    1 / D ≤ volume.real (⋃ i ∈ s, A i) := by
  let B := fun ij : ι × ι => A ij.1 ∩ A ij.2
  let U := ⋃ i ∈ s, A i
  have hB : ∀ ij, MeasurableSet (B ij) := fun ij => (hA _).inter (hA _)
  have hU : MeasurableSet U := s.measurableSet_biUnion fun i _ => hA i
  have he (x : UnitAddCircle) :
      (2 * (c * D)) * mult s A x ≤
        mult (s ×ˢ s) B x + (c * D) ^ 2 * U.indicator (fun _ => (1 : ℝ)) x := by
    rw [show mult (s ×ˢ s) B x = _ from (mult_square s A x).symm]
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      nlinarith [sq_nonneg (mult s A x - c * D)]
    · rw [Set.indicator_of_notMem hx, mult_zero s A hx]
      simp
  have hi := integral_mono ((mult_int s hA volume).const_mul (2 * (c * D)))
    ((mult_int (s ×ˢ s) hB volume).add
      (((integrable_const (1 : ℝ)).indicator hU).const_mul ((c * D) ^ 2))) he
  simp only [Pi.add_apply] at hi
  rw [integral_add (mult_int _ hB volume)
    (((integrable_const (1 : ℝ)).indicator hU).const_mul _),
    integral_const_mul, integral_const_mul,
    mult_integral _ hA, mult_integral _ hB, h1, integral_indicator_const _ hU, smul_eq_mul, mul_one, sum_product] at hi
  change 2 * (c * D) * c ≤
    (∑ i ∈ s, ∑ j ∈ s, volume.real (A i ∩ A j)) + (c * D) ^ 2 * volume.real U at hi
  rw [div_le_iff₀ hD]
  apply (mul_le_mul_iff_right₀ (show 0 < c ^ 2 * D by positivity)).mp
  change c ^ 2 * D * 1 ≤ c ^ 2 * D * (volume.real U * D)
  linarith only [hi, h2]

end BeyondBox.PowerProbability
