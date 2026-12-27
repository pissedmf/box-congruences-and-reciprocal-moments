module

public import BeyondBox.PellGaps.Norm
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod

/-!
# Circular spacings of the first positive squares
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

def pairs (N : ℕ) : Finset (ℤ × ℤ) :=
  (Icc 1 (N : ℤ) ×ˢ Icc 1 (N : ℤ)).filter fun w ↦ w.1 < w.2

theorem mem_pairs {N : ℕ} {w : ℤ × ℤ} :
    w ∈ pairs N ↔ 0 < w.1 ∧ w.1 < w.2 ∧ w.2 ≤ N := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  omega

theorem pairs_nonempty {N : ℕ} (h : 2 ≤ N) : (pairs N).Nonempty :=
  ⟨(1, 2), mem_pairs.mpr (by simp only; omega)⟩

def denom (w : ℤ × ℤ) : ℤ := w.2 ^ 2 - w.1 ^ 2

theorem denom_allowed (w : ℤ × ℤ) (r : Bool) : Quad.Allowed r (denom w) := by
  right
  rw [denom, Int.sub_emod, Int.sq_emod_four, Int.sq_emod_four]
  omega

theorem denom_bounds {N : ℕ} {w : ℤ × ℤ} (hw : w ∈ pairs N) :
    0 < denom w ∧ denom w ≤ (N : ℤ) ^ 2 := by
  obtain ⟨hi,hij,hj⟩ := mem_pairs.mp hw
  unfold denom
  constructor
  · nlinarith
  · nlinarith

def near (x : ℝ) : ℝ := |x - round x|

def gap (α : ℝ) (N : ℕ) : ℝ :=
  if h : 2 ≤ N then
    ((pairs N).image fun w ↦ near (α * denom w)).min' ((pairs_nonempty h).image _)
  else 0

def minimizers (α : ℝ) (N : ℕ) : Finset (ℤ × ℤ) :=
  (pairs N).filter fun w ↦ near (α * denom w) = gap α N

def multiplicity (α : ℝ) (N : ℕ) : ℕ := #(minimizers α N)

def scaled (α : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ 2 * gap α N

theorem gap_attained (α : ℝ) {N : ℕ} (h : 2 ≤ N) :
    ∃ w ∈ pairs N, near (α * denom w) = gap α N := by
  rw [gap, dite_eq_left h]
  exact mem_image.mp (min'_mem _ _)

theorem gap_le (α : ℝ) {N : ℕ} {w : ℤ × ℤ} (hw : w ∈ pairs N) :
    gap α N ≤ near (α * denom w) := by
  have h : 2 ≤ N := by have := mem_pairs.mp hw; omega
  rw [gap, dite_eq_left h]
  exact min'_le _ _ (mem_image_of_mem _ hw)

theorem gap_le_error (α : ℝ) {N : ℕ} {w : ℤ × ℤ} (hw : w ∈ pairs N) (p : ℤ) :
    gap α N ≤ |α * denom w - p| := (gap_le α hw).trans (round_le _ _)

theorem gap_bounds (α : ℝ) (N : ℕ) : 0 ≤ gap α N ∧ gap α N ≤ 1 / 2 := by
  by_cases h : 2 ≤ N
  · obtain ⟨w,_,hw⟩ := gap_attained α h
    rw [← hw]
    exact ⟨abs_nonneg _,abs_sub_round _⟩
  · simp [gap,h]

theorem pair_factor {N : ℕ} {U V : ℤ} (hV : 0 < V) (h : V < U) (hN : U + V ≤ N) :
    (U - V,U + V) ∈ pairs N ∧ denom (U - V,U + V) = 4 * U * V := by
  refine ⟨mem_pairs.mpr (by simp only; omega), ?_⟩
  simp only [denom]
  ring

namespace Quad
variable (Q : Quad)

/-- Both lower bounds use a single finite-scale inequality. -/
theorem lower (r : Bool) {N : ℕ} (h : 2 ≤ N) :
    (Q.minimum r : ℝ) ≤ scaled Q.α N * (Q.S + Q.A / (2 * (N : ℝ) ^ 2)) := by
  obtain ⟨w, hw, he⟩ := gap_attained Q.α h
  obtain ⟨hq,hb⟩ := denom_bounds hw
  have h₁ : 0 < (denom w : ℝ) := by exact_mod_cast hq
  have h₂ : (denom w : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hb
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hv := Q.norm_min (p := round (Q.α * denom w)) (Or.inr hq.ne') (denom_allowed w r)
  change (Q.minimum r : ℝ) ≤ near _ * (Q.S * |(denom w : ℝ)| + Q.A * near _) at hv
  rw [abs_of_pos h₁, he] at hv
  obtain ⟨hl,hu⟩ := gap_bounds Q.α N
  refine hv.trans (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₂ Q.S_pos.le)
      (mul_le_mul_of_nonneg_left hu Q.A_pos.le)) hl) ?_)
  unfold scaled
  field_simp
  exact le_of_eq (by ring)

theorem lower_uniform {N : ℕ} (h : 2 ≤ N) :
    (Q.m : ℝ) / (Q.S + Q.A) ≤ scaled Q.α N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hb : (Q.A : ℝ) / (2 * (N : ℝ) ^ 2) ≤ Q.A := by
    apply div_le_self Q.A_pos.le
    nlinarith
  rw [div_le_iff₀ (add_pos Q.S_pos Q.A_pos)]
  exact (Q.lower false h).trans (mul_le_mul_of_nonneg_left (add_le_add_right hb _)
    (mul_nonneg (sq_nonneg _) (gap_bounds _ _).1))

end Quad
end BeyondBox.PellGaps
