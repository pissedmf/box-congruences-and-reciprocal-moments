module

public import BeyondBox.DigitPath.Base

/-!
# A rational four-digit measure at dimension 39/50
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.DigitPath
open scoped Classical

namespace BeyondBox.ApproxPath

namespace Four

/-- In the coordinate x=q/(2q+d), these are the reciprocals of the bases
in the cylinder estimate. -/
def denom (x : ℚ) (j : ℕ) := 2+(2*(j:ℚ)-3)*x

def lower : ℕ → ℚ
  | 1 => 51835/100000
  | 2 => 24305/100000
  | 3 => 14629/100000
  | _ => 9980/100000

/-- Rational lower tangents allow exact sampling without algebraic floors. -/
def line (x : ℚ) (j : ℕ) :=
  lower j * (1 - (39/25)*(denom x j / denom (10/21) j - 1))

def total (x : ℚ) := ∑ j ∈ Icc 1 4, line x j

variable {x : ℚ} {j q d : ℕ}

theorem facts (hx : 1/3 ≤ x) (hy : x ≤ 1/2) (hj : j ∈ Icc 1 4) :
    0 < lower j ∧ 0 < denom x j ∧ 0 < denom (10/21) j ∧
    0 < 1-(39/25)*(denom x j / denom (10/21) j-1) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  interval_cases j <;> norm_num [lower,denom] <;> constructor <;> linarith

theorem total_le (hx : 1/3 ≤ x) (_hy : x ≤ 1/2) : 1 ≤ total x := by
  have hi : Icc 1 4 = ({1,2,3,4} : Finset ℕ) := by decide
  rw [total,hi]
  norm_num [line,lower,denom]
  linarith

theorem lower_le (hj : j ∈ Icc 1 4) :
    (lower j : ℝ) ≤ (denom (10/21) j : ℝ) ^ (-(39/25):ℝ) := by
  obtain ⟨_,_,hpos,_⟩ := facts (show 1/3 ≤ (10/21:ℚ) by norm_num) (by norm_num) hj
  have h : 0 < (denom (10/21) j : ℝ) := by exact_mod_cast hpos
  apply le_of_pow_le_pow_left₀ (n:=25) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast h.le,show (-(39/25):ℝ)*(25:ℕ) = -(↑(39:ℕ):ℝ) by norm_num,
    Real.rpow_neg h.le,Real.rpow_natCast]
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  interval_cases j <;> norm_num [lower,denom]

theorem tangent {y : ℝ} (hy : 0 < y) :
    1 - (39/25)*(y-1) ≤ y ^ (-(39/25):ℝ) := by
  rw [Real.rpow_def_of_pos hy]
  linarith [Real.log_le_sub_one_of_pos hy,Real.add_one_le_exp (Real.log y * (-(39/25)))]

theorem line_pos (hx : 1/3 ≤ x) (hy : x ≤ 1/2) (hj : j ∈ Icc 1 4) : 0 < line x j :=
  mul_pos (facts hx hy hj).1 (facts hx hy hj).2.2.2

theorem line_le (hx : 1/3 ≤ x) (hy : x ≤ 1/2) (hj : j ∈ Icc 1 4) :
    (line x j : ℝ) ≤ (denom x j : ℝ) ^ (-(39/25):ℝ) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := facts hx hy hj
  have hd : 0 < (denom x j : ℝ) := by exact_mod_cast h₁
  have he : 0 < (denom (10/21) j : ℝ) := by exact_mod_cast h₂
  have hf := Rat.cast_nonneg (K:=ℝ) |>.mpr h₃.le
  push_cast at hf
  have hm := mul_le_mul (lower_le hj) (tangent (div_pos hd he)) hf (by positivity)
  rw [← Real.mul_rpow he.le (by positivity),mul_div_cancel₀ _ he.ne'] at hm
  unfold line
  push_cast
  exact hm

def coord (d q : ℕ) : ℚ := q/(2*(q:ℚ)+d)

theorem coord_bounds (hq : 0 < q) (hd : d ≤ q) :
    1/3 ≤ coord d q ∧ coord d q ≤ 1/2 := by
  have hp : 0 < (q:ℚ) := by exact_mod_cast hq
  have hu : (d:ℚ) ≤ q := by exact_mod_cast hd
  rw [coord,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) d]

def law : Law where
  B := fun _ => 4
  Bpos := fun _ => by decide
  w := fun _ d q j => line (coord d q) j / total (coord d q)
  pos := by
    intro n d q hq hd j hj
    obtain ⟨hx,hy⟩ := coord_bounds hq hd
    exact div_pos (line_pos hx hy hj) (zero_lt_one.trans_le (total_le hx hy))
  total := by
    intro n d q hq hd
    obtain ⟨hx,hy⟩ := coord_bounds hq hd
    rw [← Finset.sum_div]
    exact div_self (zero_lt_one.trans_le (total_le hx hy)).ne'

theorem weight_bound (n d q : ℕ) (hq : 0 < q) (hd : d ≤ q) (j : ℕ)
    (hj : j ∈ Icc 1 4) :
    (law.w n d q j : ℝ) ≤
      ((2*(q:ℝ)+d)/(2*(j*(q:ℝ)+d)+q)) ^ (2*(0.78:ℝ)) := by
  obtain ⟨hx,hy⟩ := coord_bounds hq hd
  have hw : law.w n d q j ≤ line (coord d q) j :=
    div_le_self (line_pos hx hy hj).le (total_le hx hy)
  refine le_trans (Rat.cast_le.mpr hw) ((line_le hx hy hj).trans ?_)
  rw [Real.rpow_neg_eq_inv_rpow, show 39/25 = (2:ℝ)*0.78 by norm_num]
  apply le_of_eq
  congr 1
  unfold denom coord
  push_cast
  rw [inv_eq_one_div]
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [show 2 + (2*(j:ℝ)-3)*(q/(2*(q:ℝ)+d)) =
    (2*(j*(q:ℝ)+d)+q)/(2*(q:ℝ)+d) by field_simp; ring]
  rw [one_div,inv_div]

end Four

end BeyondBox.ApproxPath
