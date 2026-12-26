module

public import BeyondBox.Windows.Gap
public import BeyondBox.Hyperbola.Full
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Orthogonality over every positive modulus
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Thin
open scoped Topology

namespace Targets

variable {a z : ℤ} {q h i j k d m n u v : ℕ} {x y A B C X ε ρ η θ δ H : ℝ} {r : ℚ}

variable [NeZero q]

def char (x : ZMod q) : ℂ := ZMod.stdAddChar x

theorem unit (x : ZMod q) : ‖char x‖ = 1 := Circle.norm_coe _

@[simp] theorem at_zero : char (0 : ZMod q) = 1 := AddChar.map_zero_eq_one _

theorem addition (x y : ZMod q) : char (x+y) = char x * char y :=
  AddChar.map_add_eq_mul _ _ _

theorem times (x : ZMod q) (j : ℕ) : char (x*(j:ZMod q)) = char x ^ j := by
  rw [mul_comm,← nsmul_eq_mul]
  exact AddChar.map_nsmul_eq_pow _ _ _

theorem ortho (x : ZMod q) :
    ∑ h ∈ range q, char (x*(h:ZMod q)) = if x = 0 then (q:ℂ) else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have he : char x ≠ 1 := fun h => hx (ZMod.injective_stdAddChar (h.trans at_zero.symm))
  simp only [times,ite_eq_right hx]
  rw [geom_sum_eq he,← times,ZMod.natCast_self,mul_zero,at_zero,sub_self,zero_div]

def progression (x : ZMod q) (m : ℕ) : ℂ :=
  ∑ j ∈ segmentN m, char (x*(j:ZMod q))

theorem shifted (x : ZMod q) (m : ℕ) :
    progression x m = char x * ∑ i ∈ range m, char x ^ i := by
  rw [progression,segmentN,← Ico_succ_right_eq_Icc,sum_Ico_eq_sum_range,mul_sum]
  simp only [Order.succ_eq_add_one,add_tsub_cancel_right,Nat.cast_add,Nat.cast_one,
    mul_add,mul_one,addition,times]

@[simp] theorem progression_zero (m : ℕ) : progression (0 : ZMod q) m = m := by
  simp [progression,segment_card]

theorem bound (x : ZMod q) (m : ℕ) :
    ‖progression x m‖ * ‖char x - 1‖ ≤ 2 := by
  rw [shifted,norm_mul,unit,one_mul,← norm_mul,geom_sum_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,unit,one_pow,norm_one]
  norm_num

end Targets

end BeyondBox.Pairs
