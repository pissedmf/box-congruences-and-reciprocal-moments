module

public import BeyondBox.Strips.Comparison
public import BeyondBox.Dilation.Anchored

/-!
# Choosing the logarithmic aspect ratio
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {η z x y a b' : ℝ}

def shiftSize (J : ℝ) := ⌊J/2⌋₊

theorem shift_le (hj : 1 ≤ J) : (shiftSize J:ℝ) ≤ J/2 :=
  Nat.floor_le (by linarith)

theorem shift_lower (J : ℝ) : J/2 < shiftSize J + 1 := Nat.lt_floor_add_one _

structure Fits (C J A B : ℝ) : Prop where
  fst : -J/2 ≤ A
  snd : -J/2 ≤ B
  left : exp A ≤ C
  right : exp B ≤ C

theorem fit (A B : ℝ) (ha : exp A ≤ C) (hb : exp B ≤ C) :
    ∀ᶠ J : ℝ in atTop, Fits C J A B := by
  filter_upwards [eventually_ge_atTop (-2*A),eventually_ge_atTop (-2*B)] with J ha' hb'
  exact ⟨by linarith,by linarith,ha,hb⟩

variable (f : Fits C J A B)
include f

theorem Fits.area : exp (A+B) ≤ C^2 := by
  rw [exp_add,sq]
  exact mul_le_mul f.left f.right (exp_pos _).le ((exp_pos _).le.trans f.left)

theorem Fits.sides (hx : 0 < X) (hj : 1 ≤ J) (hk : 0 ≤ k) (hu : k ≤ J/2) :
    Sides C X J (exp (A-k)*X) (exp (B+k)*X) := by
  have hc := (exp_pos _).trans_le f.left
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [mul_mul_mul_comm,← exp_add,show A-k+(B+k)=A+B by ring,← sq]
    exact mul_le_mul_of_nonneg_right f.area (by positivity)
  · rw [div_eq_mul_inv,← exp_neg,mul_comm X]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [f.fst])) hx.le
  · rw [div_eq_mul_inv,← exp_neg,mul_comm X]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [f.snd])) hx.le
  · rw [sub_eq_add_neg,exp_add,mul_right_comm C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul f.left (exp_le_exp.mpr (by linarith)) (exp_pos _).le hc.le) hx.le
  rw [exp_add,mul_right_comm C]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul f.right (exp_le_exp.mpr hu) (exp_pos _).le hc.le) hx.le

theorem Fits.small (hx : 0 < X) (hj : 1 ≤ J) :
    Sides C X J (exp A*X) (exp B*X) := by
  simpa using f.sides hx hj (le_refl (0:ℝ)) (by linarith)

theorem Fits.long (hx : 0 < X) (hj : 1 ≤ J) :
    Sides C X J (exp (A-shiftSize J)*X) (exp (B+shiftSize J)*X) :=
  f.sides hx hj (Nat.cast_nonneg _) (shift_le hj)

end Thin

end BeyondBox.Pairs
