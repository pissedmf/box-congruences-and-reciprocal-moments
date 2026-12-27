module

public import BeyondBox.RankStrata.Main
public import BeyondBox.TwistParameters.Model
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Polar integrability and a common lower sector
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real BeyondBox.TwistParameters
open scoped Classical

namespace BeyondBox.RankAssembly


variable {A U : Type} [MeasurableSpace A] [MeasurableSpace U] {σ : Measure A}
    {Z : ℕ → A → ℝ}

/-- A nonempty real sector with a uniform radial margin for every positive index. -/
structure Sector (σ : Measure A) (Z : ℕ → A → ℝ) where
  set : Set A
  measurable : MeasurableSet set
  measure : 0 < σ.real set
  r : ℝ
  positive : 0 < r
  lower : ∀ t, 0 < t → ∀ x ∈ set, r ≤ Z t x

theorem slice_integrable (ξ : Measure (A × U)) [IsFiniteMeasure ξ]
    {R : A × U → ℝ} {Y : A → ℝ} {B : ℝ} (hR : Measurable R) (hY : Measurable Y)
    (hb : ∀ x, 0 ≤ R x ∧ R x ≤ B) (h : ∀ a, 0 ≤ Y a) :
    Integrable (fun x => Polar.slice (R x) (Y x.1)) ξ := by
  have hm : Measurable (fun x => Polar.slice (R x) (Y x.1)) := by
    unfold Polar.slice
    exact ((hR.min (hY.comp measurable_fst)).pow_const (2:ℕ)).div_const _
  refine Integrable.of_bound hm.aestronglyMeasurable (B^2 / 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Polar.slice_bound (hb x).1 (hb x).2 (h _)

theorem sector_area [IsFiniteMeasure σ] (ξ : Measure U) [IsFiniteMeasure ξ]
    (Q : Sector σ Z) {R : A × U → ℝ} {a : ℝ} {t : ℕ} (ht : 0 < t) (ha : 0 ≤ a)
    (hR : ∀ x, a ≤ R x)
    (hi : Integrable (fun x => Polar.slice (R x) (Z t x.1)) (σ.prod ξ)) :
    (σ.real Q.set * (min a Q.r ^ 2 / 2)) * ξ.real Set.univ ≤
      ∫ x, Polar.slice (R x) (Z t x.1) ∂σ.prod ξ := by
  have h := Polar.sector (μ := σ.prod ξ) (Q.measurable.prod MeasurableSet.univ)
    (le_min ha Q.positive.le) (fun x hx => ⟨(min_le_left _ _).trans (hR x),
      (min_le_right _ _).trans (Q.lower t ht x.1 hx.1)⟩) hi
  rw [measureReal_prod_prod] at h
  exact le_trans (le_of_eq (by ring)) h

theorem area_ceiling {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {R Y : Ω → ℝ} {B C α m : ℝ} {t : ℕ}
    (hr : ∀ x, 0 ≤ R x ∧ R x ≤ B) (hy : ∀ x, 0 ≤ Y x)
    (hm : μ.real Set.univ = α * m) (hm' : 0 ≤ m) (hz : t = 0 → m = 0)
    (hC : B^2 / 2 * α ≤ C) (hc : 0 < C) :
    |∫ x, Polar.slice (R x) (Y x) ∂μ| ≤ C * m * (t:ℝ)^(3/4:ℝ) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B^2/2) (Eventually.of_forall fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact Polar.slice_bound (hr x).1 (hr x).2 (hy x)
  rw [hm, ← mul_assoc]
  by_cases ht : t = 0
  · simp [hz ht]
  have h1 : 1 ≤ (t:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  exact (mul_le_mul_of_nonneg_right hC hm').trans
    (le_mul_of_one_le_right (mul_nonneg hc.le hm') (Real.one_le_rpow h1 (by norm_num)))

variable {V J I Ω : Type} [Fintype I] [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    {F : Form V} {D : Degrees J I} {accepted : ℝ → Finset V}
    {u : V → J → I → ℝ} {c β : ℝ} {W : Binding Ω F D accepted u c β}
    (S : Binding.Samples W)

omit [MeasurableSpace Ω] in
theorem radius_bound (x : Ω) : 0 ≤ W.radius x ∧ W.radius x ≤ S.disk :=
  ⟨(exp_pos _).le.trans (W.bounds x).1,
   (W.bounds x).2.trans (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le S.error))⟩

/-- Measurability follows from the sampled upper radii, with no extra
regularity hypothesis on the limit. -/
theorem measurable_radius
    (hs : ∀ L : ℝ, 1 ≤ L → Measurable (S.bracket L true)) : Measurable W.radius := by
  let f := fun L : ℝ => S.bracket (max L 1) true
  apply measurable_of_tendsto_metrizable' atTop (f := f) (fun L => hs _ (le_max_right _ _))
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_rpow_neg_atTop S.exponent.1).const_mul (2 * exp W.B * S.E)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  simpa only [f, max_eq_left hL, Real.dist_eq] using S.change_radius hL true x

end BeyondBox.RankAssembly
