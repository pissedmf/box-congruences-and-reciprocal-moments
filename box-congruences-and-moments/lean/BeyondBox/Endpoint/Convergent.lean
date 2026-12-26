module

public import BeyondBox.Endpoint.Necessary

/-!
# Rational coordinates for Mathlib's continued-fraction convergents
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

namespace CF

variable {b : ℚ}

def tail (x : ℝ) := (Int.fract x)⁻¹
def step (x : ℝ) (r : ℚ) : ℚ := ⌊x⌋ + r⁻¹

theorem next (h : Irrational α) : Irrational (tail α) ∧ 1 < tail α := by
  have hp := Int.fract_pos.mpr (h.ne_int _)
  rw [tail,← Int.self_sub_floor]
  exact ⟨(h.sub_intCast _).inv,by rw [Int.self_sub_floor]; exact (one_lt_inv₀ hp).mpr (Int.fract_lt_one _)⟩

theorem equation (h : Irrational α) : α * tail α = ⌊α⌋ * tail α + 1 := by
  have hp := Int.fract_pos.mpr (h.ne_int _)
  have he : (α-⌊α⌋)*tail α = 1 := by rw [Int.self_sub_floor,tail,mul_inv_cancel₀ hp.ne']
  linarith

theorem cap (h : 1 ≤ α) : 1 ≤ (⌊α⌋:ℝ) :=
  by exact_mod_cast ((Int.le_floor.mpr (by simpa using h)) : 1 ≤ ⌊α⌋)

theorem positive (h : Irrational α) (hp : 1 ≤ α) (n : ℕ) :
    0 < (α.convergent n).num := by
  rw [Rat.num_pos]
  induction n generalizing α with
  | zero => rw [convergent_zero]; exact_mod_cast
      (by exact_mod_cast (zero_lt_one.trans_le (cap hp)) : (0:ℤ) < ⌊α⌋)
  | succ n ih =>
    obtain ⟨hi,hu⟩ := next h
    rw [convergent_succ]
    exact add_pos (by exact_mod_cast
      (by exact_mod_cast (zero_lt_one.trans_le (cap hp)) : (0:ℤ) < ⌊α⌋))
      (inv_pos.mpr (ih hi hu.le))

theorem denominator (α : ℝ) (hp : 0 < r.num) :
    ((step α r).den:ℝ) = r.num := by
  rw [step,Rat.intCast_add_den,Rat.den_inv,ite_eq_right hp.ne']
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg hp.le]

theorem numerator (α : ℝ) (hp : 0 < r.num) :
    ((step α r).num:ℝ) = ⌊α⌋ * (r.num:ℝ) + r.den := by
  have ht : 0 < (r.num:ℝ) := by exact_mod_cast hp
  have hd : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have he : ((step α r):ℝ) = (⌊α⌋:ℝ)+((r:ℝ))⁻¹ := by simp [step]
  rw [Rat.cast_def,denominator α hp,Rat.cast_def,div_eq_iff ht.ne'] at he
  rw [he]
  field_simp

structure Link (α : ℝ) (r b : ℚ) : Prop where
  grow : r.den ≤ b.den
  greater : 1 ≤ α → r.num < b.num
  det : |(b.num:ℝ)*r.den - (r.num:ℝ)*b.den| = 1
  mix : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ α*(b.den+θ*r.den) = b.num+θ*r.num

end CF

end Endpoint

end BeyondBox.Pairs
