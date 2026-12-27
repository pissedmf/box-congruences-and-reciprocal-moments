module

public import BeyondBox.BilliardLaw.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Summing the singular overlap weight
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- Singular weight in the long-range overlap estimate. -/
def skew (i j : ℕ) : ℝ := ((j : ℝ) / (j - i : ℕ)) ^ (7 / 10 : ℝ)

theorem skew_nonneg (i j : ℕ) : 0 ≤ skew i j := by unfold skew; positivity

private theorem reciprocal_step (k : ℕ) :
    (1 : ℝ) / ((k : ℝ) + 1) ^ (7/10 : ℝ) ≤
      4 * ((((k : ℝ) + 1) ^ (3/10 : ℝ)) - (k : ℝ) ^ (3/10 : ℝ)) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hs : (-1 : ℝ) ≤ -(1 / ((k : ℝ) + 1)) := by
    rw [neg_le_neg_iff, div_le_iff₀ hk]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := rpow_one_add_le_one_add_mul_self hs
    (by norm_num : (0 : ℝ) ≤ 3/10) (by norm_num)
  have h' := mul_le_mul_of_nonneg_right h
    (show 0 ≤ ((k : ℝ) + 1) ^ (3/10 : ℝ) by positivity)
  rw [← mul_rpow (by linarith) hk.le,
    show (1 + -(1 / ((k : ℝ) + 1))) * ((k : ℝ) + 1) = k by field_simp; ring] at h'
  have he : 1 / ((k : ℝ) + 1) ^ (7/10 : ℝ) =
      (1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) ^ (3/10 : ℝ) := by
    field_simp
    rw [← rpow_add hk]
    norm_num
  rw [he]
  linarith [show 0 ≤ 1 / ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (3/10 : ℝ) by positivity]

theorem sum_skew (j : ℕ) : ∑ i ∈ range j, skew i j ≤ 4 * (j : ℝ) := by
  rw [← sum_range_reflect (fun i => skew i j) j]
  have h (k : ℕ) (hk : k ∈ range j) : skew (j - 1 - k) j ≤
      4 * (j : ℝ) ^ (7/10 : ℝ) *
        (((k+1 : ℕ) : ℝ) ^ (3/10 : ℝ) - (k : ℝ) ^ (3/10 : ℝ)) := by
    have hk' := mem_range.mp hk
    rw [skew, show j - (j - 1 - k) = k+1 by omega, Nat.cast_add, Nat.cast_one,
      div_rpow (by positivity) (by positivity)]
    rw [div_eq_mul_one_div]
    exact le_trans le_rfl
      ((mul_le_mul_of_nonneg_left (reciprocal_step k) (by positivity)).trans (le_of_eq (by ring)))
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, sum_range_sub (fun k : ℕ => (k : ℝ) ^ (3/10 : ℝ)),
    Nat.cast_zero, Real.zero_rpow (by norm_num : (3/10 : ℝ) ≠ 0), sub_zero, mul_assoc,
    ← Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity)]
  norm_num

theorem skew_increasing {i h j : ℕ} (hi : i ≤ h) (hh : h < j) : skew i j ≤ skew h j := by
  have hj : 0 < j - h := by omega
  unfold skew
  refine rpow_le_rpow (by positivity) ?_ (by positivity)
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact_mod_cast Nat.sub_le_sub_left hi j

theorem weighted_skew {w : ℕ → ℝ} (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i) (j : ℕ) :
    ∑ i ∈ range j, w i * skew i j ≤ 4 * ∑ i ∈ range j, w i := by
  by_cases hj : j = 0
  · simp [hj]
  have h (i : ℕ) (hi : i ∈ range j) (k : ℕ) (hk : k ∈ range j) :
      w i * skew i j + w k * skew k j ≤ w i * skew k j + w k * skew i j := by
    rcases le_total i k with hik|hki
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hw hik))
        (sub_nonneg.mpr (skew_increasing hik (mem_range.mp hk)))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (hw hki))
        (sub_nonneg.mpr (skew_increasing hki (mem_range.mp hi)))]
  have hh := sum_le_sum fun i hi => sum_le_sum (h i hi)
  simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum, ← sum_mul] at hh
  rw [← mul_sum] at hh
  have h₀ := mul_le_mul_of_nonneg_right (sum_skew j) (sum_nonneg
    (s := range j) fun i _ => hw₀ i)
  exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < j)

def geomTerm (w : ℕ → ℝ) (q : ℝ) (i j : ℕ) :=
  if i ≤ j then w i * q ^ (j - i) else 0

def skewTerm (w : ℕ → ℝ) (i j : ℕ) :=
  if i < j then w i * skew i j * w j else 0

theorem geom_row (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (J i : ℕ) : ∑ j ∈ range J, geomTerm w q i j ≤ w i * (1 - q)⁻¹ := by
  unfold geomTerm
  rw [← sum_filter, ← mul_sum, ← tsum_geometric_of_lt_one hq.le hq']
  refine mul_le_mul_of_nonneg_left ?_ (hw _)
  have h : Set.InjOn (fun j => j - i)
      ((↑((range J).filter (i ≤ ·))) : Set ℕ) := by
    intro a ha b hb he
    change a - i = b - i at he
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    omega
  rw [← sum_image h]
  exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ (fun _ _ => by positivity)

theorem skew_col {w : ℕ → ℝ} (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i)
    {J j : ℕ} (hj : j ∈ range J) :
    ∑ i ∈ range J, skewTerm w i j ≤ 4 * (∑ i ∈ range J, w i) * w j := by
  have hj' := mem_range.mp hj
  have he : (range J).filter (· < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  unfold skewTerm
  rw [← sum_filter, he, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ((weighted_skew hw hw₀ j).trans ?_) (hw₀ j)
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono hj'.le) (fun _ _ _ => hw₀ _)) (by norm_num)

theorem pair_sum {w : ℕ → ℝ} (hw : Antitone w) (hw₀ : ∀ i, 0 ≤ w i)
    {q : ℝ} (hq : 0 < q) (hq' : q < 1) (J : ℕ) :
    ∑ i ∈ range J, ∑ j ∈ range J,
      (geomTerm w q i j + geomTerm w q j i + skewTerm w i j + skewTerm w j i) ≤
      2 * (1 - q)⁻¹ * (∑ i ∈ range J, w i) + 8 * (∑ i ∈ range J, w i) ^ 2 := by
  have hgeom := sum_le_sum (s := range J) (fun i _ => geom_row w hw₀ hq hq' J i)
  rw [← sum_mul] at hgeom
  have hskew := sum_le_sum (s := range J) (fun _ hj => skew_col hw hw₀ hj)
  rw [← mul_sum] at hskew
  have hgeom' := hgeom
  have hskew' := hskew
  rw [sum_comm] at hgeom' hskew'
  simp_rw [sum_add_distrib]
  linarith

def boundTerm (w : ℕ → ℝ) (q : ℝ) (i j : ℕ) :=
  geomTerm w q i j + geomTerm w q j i + skewTerm w i j + skewTerm w j i

theorem term_flip (w : ℕ → ℝ) (q : ℝ) (i j : ℕ) :
    boundTerm w q i j = boundTerm w q j i := by unfold boundTerm; ring

theorem term_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {q : ℝ} (hq : 0 < q) (i j : ℕ) :
    0 ≤ boundTerm w q i j := by
  have hi := hw i
  have hj := hw j
  have h₁ := skew_nonneg i j
  have h₂ := skew_nonneg j i
  unfold boundTerm geomTerm skewTerm
  split_ifs <;> positivity

end BeyondBox.BilliardLaw
