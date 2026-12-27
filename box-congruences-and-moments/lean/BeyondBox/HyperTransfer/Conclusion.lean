module

public import BeyondBox.HyperTransfer.Origin
public import Mathlib.Algebra.Order.Round

/-!
# Averaged modular hyperbolas and the quadratic statistic
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.HyperTransfer

open scoped Topology

open BeyondBox.HyperTranslate

variable {α σ s b : ℝ}

/-- Transfer with the irrationality exponent used in the original pair-law library. -/
theorem transfer_b03 (h : Admissible σ b)
    (hm : FourthCriterion b (1-σ*b) ∨ RowCriterion b (1-σ*b))
    (hi : Irrational α) (he : Limit.exponent α = (2:ℝ)) (hs : 0 < s) :
    Tendsto (value α σ s) atTop (𝓝 s) :=
  transfer_origin
    (origin_of_squares h.bp (persistence h.bp h.b1 h.cp h.c1 hm))
    h (typeTwo_of_exponent hi he) hs

/-- Distance to the nearest integer. -/
def nearest (x : ℝ) := |x-round x|

/-- The unnormalized increasing-index count in the combined paper. -/
def countDifferences (α σ s : ℝ) (N : ℕ) : ℕ :=
  ((Size.segmentN N ×ˢ Size.segmentN N).filter (fun p =>
    p.1 < p.2 ∧ nearest (α*((p.2:ℝ)^2-(p.1:ℝ)^2)) ≤ s*(N:ℝ)^(-σ))).card

theorem count_eq (α σ s : ℝ) (N : ℕ) :
    countDifferences α σ s N = (Limit.pairs (near α σ s N) N).card := by
  unfold countDifferences Limit.pairs
  apply congrArg Finset.card
  ext ⟨i,j⟩
  simp only [mem_filter]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hij
  have hle : i^2 ≤ j^2 := Nat.pow_le_pow_left hij.le _
  rw [near,Nat.cast_sub hle,Nat.cast_pow,Nat.cast_pow,rpow_neg (by positivity),
    ← div_eq_mul_inv,nearest]
  constructor
  · intro h
    exact ⟨_,h⟩
  rintro ⟨z,hz⟩
  exact (round_le _ _).trans hz

theorem count_limit (hs : 0 < s) (hv : Tendsto (value α σ s) atTop (𝓝 s)) :
    Tendsto (fun N : ℕ => (countDifferences α σ s N : ℝ) / (s*(N:ℝ)^(2-σ)))
      atTop (𝓝 1) := by
  have hh := hv.div_const s
  rw [div_self hs.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [value,count_eq,rpow_sub (by positivity),rpow_two]
  field_simp

theorem count_asymptotic (h : Admissible σ b)
    (hm : FourthCriterion b (1-σ*b) ∨ RowCriterion b (1-σ*b))
    (hi : Irrational α) (he : reducedExponent α = (2:ℝ)) (hs : 0 < s) :
    Tendsto (fun N : ℕ => (countDifferences α σ s N : ℝ) / (s*(N:ℝ)^(2-σ)))
      atTop (𝓝 1) :=
  count_limit hs (transfer h hm hi he hs)

theorem row_gap_endpoints : rowGap (7/11) = 1/11 ∧ rowGap (20/31) = 2/31 := by
  rw [(optimal_gap (b:=7/11) (by norm_num)).1,(optimal_gap (b:=20/31) le_rfl).1]
  norm_num

theorem gap_decreases : StrictAntiOn rowGap (Set.Icc (7/11:ℝ) (20/31)) := by
  intro x hx y hy hxy
  rw [(optimal_gap hx.2).1,(optimal_gap hy.2).1]
  linarith

end BeyondBox.HyperTransfer
