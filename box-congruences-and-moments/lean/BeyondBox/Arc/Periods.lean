module

public import BeyondBox.Arc.Block

/-!
# From complete periods to an arbitrary positive interval
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Arc

variable {r : ℚ} {d i j : ℕ} {a z t : ℤ}

variable {α u l : ℝ}

theorem translate (α u l : ℝ) (m n : ℕ) :
    inside α u l (m+n) ↔ inside α (u-α*m) l n := by
  unfold inside
  apply exists_congr
  intro z
  simp only [Set.mem_Ico,Nat.cast_add]
  constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith

theorem as_sum (α u l : ℝ) (X : ℕ) :
    count α u l X = ∑ n ∈ range X, if inside α u l (1+n) then (1:ℝ) else 0 := by
  rw [count,hits,segmentN,← sum_boole,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]

theorem append (α u l : ℝ) (X Y : ℕ) :
    count α u l (X+Y) = count α u l X + count α (u-α*X) l Y := by
  rw [as_sum,sum_range_add,as_sum,as_sum]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  simp only [show 1+(X+n)=X+(1+n) by omega,translate α u l X]

theorem mono (α u l : ℝ) : Monotone (count α u l) := by
  intro x y h
  apply Nat.cast_le.mpr
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

theorem periods (h : close α r) (h₀ : 0 ≤ l) (h₁ : l ≤ 1) (u : ℝ) (m : ℕ) :
    |count α u l (r.den*m) - (r.den:ℝ)*m*l| ≤ 3*m := by
  induction m with
  | zero => simp [as_sum]
  | succ m ih =>
    rw [Nat.mul_succ,append,Nat.cast_succ]
    have he := block h h₀ h₁ (u-α*(r.den*m:ℕ))
    rw [abs_le] at ih he ⊢
    constructor <;> linarith

theorem discrepancy (h : close α r) (h₀ : 0 ≤ l) (h₁ : l ≤ 1) (u : ℝ) (X : ℕ) :
    |count α u l X - X*l| ≤ 3*((X:ℝ)/r.den + 1) + r.den*l := by
  let m := X / r.den
  have hlo := (abs_le.mp (periods h h₀ h₁ u m)).1
  have hup := (abs_le.mp (periods h h₀ h₁ u (m+1))).2
  rw [Nat.cast_add,Nat.cast_one] at hup
  have hm : (m:ℝ) ≤ X/r.den := Nat.cast_div_le
  have hx : r.den*m ≤ X := Nat.mul_div_le _ _
  have hy : X ≤ r.den*(m+1) := by
    rw [mul_add,mul_one,mul_comm r.den m]
    exact (Nat.lt_div_mul_add r.den_pos).le
  have hx' := Nat.cast_le (α := ℝ) |>.mpr hx
  have hy' := Nat.cast_le (α := ℝ) |>.mpr hy
  push_cast at hx' hy'
  rw [abs_le]
  constructor
  · linarith [mono α u l hx,mul_le_mul_of_nonneg_right hy' h₀]
  linarith [mono α u l hy,mul_le_mul_of_nonneg_right hx' h₀]

end Arc

end BeyondBox.Pairs
