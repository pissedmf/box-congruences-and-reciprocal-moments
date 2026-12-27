module

public import BeyondBox.CubicFourier.Loss
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Weil estimates for individual root covers imply centered cancellation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

variable {I Y : Type*} [Fintype Y]

/-- A smooth model of each nonempty root cover records its genus and precisely
how many points above the excluded finite set and infinity must be removed. -/
structure WeilModel (s : Finset I) (r : I → Y → ℂ) (D : ℝ) where
  genus : ℕ
  points : ℕ
  removed : ℕ
  gBound : (genus : ℝ) ≤ D
  rBound : (removed : ℝ) ≤ D
  count : (∑ y, ∏ i ∈ s, r i y) + removed = (points : ℂ)
  weil : |(points : ℝ) - (Fintype.card Y + 1)| ≤
    2 * genus * Real.sqrt (Fintype.card Y)

theorem model_error {s : Finset I} {r : I → Y → ℂ} {D : ℝ}
    (W : WeilModel s r D) (hY : 1 ≤ Fintype.card Y) :
    ‖(∑ y, ∏ i ∈ s, r i y) - (Fintype.card Y : ℂ)‖ ≤
      (3 * D + 1) * Real.sqrt (Fintype.card Y) := by
  have hq : (1 : ℝ) ≤ Fintype.card Y := by exact_mod_cast hY
  have hs := Real.one_le_sqrt.mpr hq
  have hr := W.rBound
  have hg := W.gBound
  have hw := W.weil
  have hg' := mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg (Fintype.card Y))
  have hD : 0 ≤ D := le_trans (by positivity) hr
  have hd := mul_le_mul_of_nonneg_left hs hD
  rw [eq_sub_of_add_eq W.count]
  have he : (W.points : ℂ) - W.removed - Fintype.card Y =
      (((W.points : ℝ) - W.removed - Fintype.card Y : ℝ) : ℂ) := by simp
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨h1,h2⟩ := abs_le.mp hw
  exact abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) W.removed]⟩

/-- Every main term, including that of the empty product, cancels exactly. -/
theorem center_identity (s : Finset I) (hs : s.Nonempty) (r : I → Y → ℂ) :
    (∑ y, ∏ i ∈ s, (r i y - 1)) = ∑ t ∈ s.powerset,
      ((∑ y, ∏ i ∈ t, r i y) - (Fintype.card Y : ℂ)) * ∏ _i ∈ s \ t, (-1 : ℂ) := by
  classical
  have hzero : (∑ t ∈ s.powerset, (Fintype.card Y : ℂ) * ∏ _i ∈ s \ t, (-1 : ℂ)) = 0 := by
    have h := prod_add (fun _ : I => (1 : ℂ)) (fun _ => -1) s
    obtain ⟨i,hi⟩ := hs
    have h0 : (∏ _i ∈ s, (0 : ℂ)) = 0 := prod_eq_zero hi rfl
    simp only [add_neg_cancel, prod_const_one, one_mul, h0] at h
    rw [← mul_sum, ← h, mul_zero]
  simp_rw [sub_mul]
  rw [sum_sub_distrib, hzero, sub_zero]
  simp_rw [sub_eq_add_neg]
  have he (y : Y) := prod_add (fun i => r i y) (fun _ => -1) s
  simp_rw [he, sum_mul]
  rw [sum_comm]

theorem centered_bound (s : Finset I) (hs : s.Nonempty) (r : I → Y → ℂ) {D : ℝ}
    (hD : 0 ≤ D) (hY : 1 ≤ Fintype.card Y)
    (models : ∀ t ⊆ s, t.Nonempty → WeilModel t r D) :
    ‖∑ y, ∏ i ∈ s, (r i y - 1)‖ ≤
      2 ^ #s * ((3 * D + 1) * Real.sqrt (Fintype.card Y)) := by
  rw [center_identity s hs r]
  refine (norm_sum_le _ _).trans ?_
  have he : (2 : ℝ) ^ #s = (#s.powerset : ℝ) := by simp
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => ?_
  rw [norm_mul, prod_const, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  by_cases h : t.Nonempty
  · exact model_error (models t (mem_powerset.mp ht) h) hY
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [prod_empty, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_self, norm_zero]
    positivity

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

variable {Y : Type*} [Fintype Y]

/-- Bounds for the two one-dimensional weight sums on residue classes.
The progression multiplier is absorbed by permuting the classes. -/
structure PeriodMass (a b : Y → ℂ) (μ : ℂ) (L M : ℝ) : Prop where
  total : ∑ x, ‖a x‖ ≤ M * L
  row : ∀ x, ‖a x‖ * Fintype.card Y ≤ M * L
  mean : ‖μ‖ * Fintype.card Y ≤ M * L
  error : ∀ y, ‖b y - μ‖ ≤ M

private theorem rows {a b : Y → ℂ} {μ : ℂ} {L M B G : ℝ}
    (hw : PeriodMass a b μ L M) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (E : Finset Y) (K : Y → Y → ℂ) (hb : ∀ x y, ‖K x y‖ ≤ B)
    (hg : ∀ x ∉ E, ‖∑ y, K x y‖ ≤ G) :
    ‖∑ x, a x * ∑ y, K x y‖ ≤ M * L * G + #E * (M * L * B) := by
  have he (x) : ‖a x * ∑ y, K x y‖ ≤
      ‖a x‖ * G + if x ∈ E then M * L * B else 0 := by
    rw [norm_mul]
    split_ifs with hx
    · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hG))
      have hsum := sum_bound (hb x) univ
      rw [card_univ] at hsum
      refine (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw.row x) hB
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (hg _ hx) (norm_nonneg _)
  refine (norm_sum_le_of_le univ fun x _ => he x).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hw.total hG) le_rfl

/-- Absolute error for the normalized product weight before dividing by L squared.
The frequency-zero factor M^2 comes from the two one-dimensional weights. -/
theorem period_transfer {a b : Y → ℂ} {μ : ℂ} {L M B G : ℝ}
    (hw : PeriodMass a b μ L M) (hL : 0 ≤ L) (hM : 0 ≤ M) (hB : 0 ≤ B) (hG : 0 ≤ G)
    (E : Finset Y) (K : Y → Y → ℂ) (hb : ∀ x y, ‖K x y‖ ≤ B)
    (hg : ∀ x ∉ E, ‖∑ y, K x y‖ ≤ G) :
    ‖∑ x, ∑ y, a x * b y * K x y‖ * Fintype.card Y ≤
      M ^ 2 * (L ^ 2 * (G + #E * B) + L * (Fintype.card Y : ℝ) ^ 2 * B) := by
  have split : (∑ x, ∑ y, a x * b y * K x y) =
      (∑ x, a x * ∑ y, K x y) * μ + ∑ x, a x * ∑ y, (b y - μ) * K x y := by
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  have hrow (x) : ‖∑ y, (b y - μ) * K x y‖ ≤ (Fintype.card Y : ℝ) * (M * B) := by
    rw [← card_univ]
    refine sum_bound ?_ _
    intro y
    rw [norm_mul]
    exact mul_le_mul (hw.error y) (hb x y) (norm_nonneg _) hM
  have hrest : ‖∑ x, a x * ∑ y, (b y - μ) * K x y‖ ≤
      M * L * ((Fintype.card Y : ℝ) * (M * B)) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw.total (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun x _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hrow x) (norm_nonneg _)
  rw [split]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [add_mul, norm_mul, mul_assoc]
  refine (add_le_add (mul_le_mul (rows hw hB hG E K hb hg) hw.mean
    (by positivity) (by positivity)) (mul_le_mul_of_nonneg_right hrest (by positivity))).trans_eq ?_
  ring

end BeyondBox.CubicFourier
