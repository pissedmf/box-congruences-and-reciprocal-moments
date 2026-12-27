module

public import BeyondBox.CrossDistribution.Basic
public import Mathlib.Data.Int.Interval

/-!
# Exact rounding at the two open upper endpoints
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossDistribution

def block (N : ℝ) := Ico ⌈N⌉₊ ⌈2*N⌉₊

theorem mem_block {N : ℝ} {z : ℕ} : z ∈ block N ↔ N ≤ z ∧ (z:ℝ) < 2*N := by
  rw [block,mem_Ico,Nat.ceil_le,Nat.lt_ceil]

theorem block_size {N : ℝ} (hn : 0 ≤ N) : |((block N).card:ℝ) - N| ≤ 1 := by
  rw [block, Nat.card_Ico, Nat.cast_sub (Nat.ceil_le_ceil (by linarith))]
  rw [abs_le]
  constructor
  · linarith [Nat.le_ceil (2*N),Nat.ceil_lt_add_one hn]
  linarith [Nat.le_ceil N,Nat.ceil_lt_add_one (show 0 ≤ 2*N by positivity)]

def slice (L x : ℝ) : Finset ℤ := Ico ⌈L-x⌉ ⌈2*L-x⌉

theorem mem_slice {L x : ℝ} {y : ℤ} :
    y ∈ slice L x ↔ L ≤ (y:ℝ) + x ∧ (y:ℝ) + x < 2*L := by
  rw [slice, mem_Ico, Int.ceil_le, Int.lt_ceil]
  constructor <;> intro h <;> constructor <;> linarith

private theorem ceil_difference (a x : ℝ) :
    (⌈a-x⌉:ℝ) = (⌊a⌋:ℝ) - ⌊x⌋ + if Int.fract x < Int.fract a then 1 else 0 := by
  have h₁ := Int.fract_add_floor a
  have h₂ := Int.fract_add_floor x
  by_cases h : Int.fract x < Int.fract a
  · rw [ite_eq_left h]
    have he : ⌈a-x⌉ = ⌊a⌋ - ⌊x⌋ + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith [Int.fract_nonneg x,Int.fract_lt_one a]
    rw [he]
    push_cast
    rfl
  rw [ite_eq_right h,add_zero]
  have he : ⌈a-x⌉ = ⌊a⌋ - ⌊x⌋ := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [Int.fract_nonneg a,Int.fract_lt_one x]
  rw [he, Int.cast_sub]

private theorem slice_size {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    ((slice L x).card:ℝ) - L =
      ((if Int.fract x < Int.fract (2*L) then (1:ℝ) else 0) - Int.fract (2*L)) -
      ((if Int.fract x < Int.fract L then (1:ℝ) else 0) - Int.fract L) := by
  have hs : ((slice L x).card:ℤ) = ⌈2*L-x⌉ - ⌈L-x⌉ :=
    Int.card_Ico_of_le _ _ (Int.ceil_le_ceil (by linarith))
  have hr := congrArg (Int.cast : ℤ → ℝ) hs
  rw [Int.cast_natCast, Int.cast_sub, ceil_difference, ceil_difference] at hr
  linarith [Int.fract_add_floor L,Int.fract_add_floor (2*L)]

/-- Counting whole residue periods exactly leaves two fractional-part tests. -/
theorem slices {L : ℝ} (hL : 0 ≤ L) (S : Finset ℕ) (f : ℕ → ℝ) {E : ℝ}
    (hd : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      |(∑ z ∈ S, if Int.fract (f z) < b then (1:ℝ) else 0) - (S.card:ℝ)*b| ≤ E) :
    |(∑ z ∈ S, ((slice L (f z)).card:ℝ)) - (S.card:ℝ)*L| ≤ 2*E := by
  have h (b : ℝ) : |∑ z ∈ S,
      ((if Int.fract (f z) < Int.fract b then (1:ℝ) else 0) - Int.fract b)| ≤ E := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    exact hd _ (Int.fract_nonneg b) (Int.fract_lt_one b).le
  have hc : (S.card:ℝ)*L = ∑ _ ∈ S, L := by rw [sum_const, nsmul_eq_mul]
  rw [hc, ← sum_sub_distrib]
  simp only [slice_size hL]
  rw [sum_sub_distrib, two_mul E]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

end BeyondBox.CrossDistribution
